"""Settled Pow5 physical-phase Lucas defect, before suffix acquisition.

Portable adaptation of the complete Pow5 GF(2) carry donor. A phase is
u=(5**(n-cut)-1)/4 modulo 2**(cut-3), not the binary exponent n. The
opposite half sheet has the same projective digit action modulo five.
The receiver returns parity of point disagreement, not a period proof,
integer count, or chronological continuant product.
"""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.automata.lucas_rank import MaskedFace
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.ledger import LedgerReservation


def _point_image(digit: int, point: int) -> int:
    if point == 5:
        return (digit + 1) % 5
    if point == 0:
        return 5
    return (digit + 1 + pow(point, -1, 5)) % 5


_DIGITS = tuple(tuple(_point_image(digit, p) for p in range(6)) for digit in range(5))
_COLUMNS = tuple(
    tuple(sum(((word >> i) & 1) << p for i, p in enumerate(perm)) for word in range(64))
    for perm in _DIGITS
)
_DIAGONAL = sum(1 << (7 * p) for p in range(6))


def _move(word: int, a: int, b: int) -> int:
    return sum(
        _COLUMNS[b][(word >> (6 * i)) & 63] << (6 * j) for i, j in enumerate(_DIGITS[a])
    )


@dataclass(frozen=True, slots=True)
class LucasCarryReadout:
    parity_mask: int
    prefix_bits: int
    rank_intervals: int
    stages: int
    peak_modes: int
    work: int


class _CarryWork:
    def __init__(self, limit: int) -> None:
        self.limit = require_integer(limit, "Lucas carry work", 0, 1_000_000)
        self.used = 0

    def charge(self, units: int) -> None:
        if self.used + units > self.limit:
            raise BlockContextBudgetExceeded("Lucas carry coefficient budget exceeded")
        self.used += units


def _prefix_modes(
    initial: tuple[int, ...],
    powers: tuple[int, ...],
    multipliers: tuple[int, ...],
    face: MaskedFace,
    bits: int,
    columns: int,
    work: _CarryWork,
    scratch: LedgerReservation,
    mode_nodes: int,
) -> tuple[set[tuple[int, ...]], int, int]:
    gap = bits - columns
    extent = 1 << gap
    lower = MaskedFace(face.free & (extent - 1), face.fixed & (extent - 1))
    scales = tuple(p * m for p, m in zip(powers, multipliers, strict=True))
    bounds = tuple(
        (
            (c + a * lower.fixed) // extent,
            (c + a * (lower.fixed | lower.free)) // extent,
        )
        for c, a in zip(initial, scales, strict=True)
    )
    span = 1 + sum(hi - lo for lo, hi in bounds)
    word_cost = 1 + sum((a.bit_length() + gap + 63) // 64 for a in scales)
    if lower.free and (
        span >= 1 << lower.free.bit_count()
        or span * (word_cost + lower.rank_words) > work.limit - work.used
    ):
        scratch.reserve(nodes=mode_nodes)
        return {initial}, 0, 0
    if not lower.free:
        work.charge(word_cost)
        scratch.reserve(nodes=mode_nodes)
        return (
            {
                tuple(
                    lo % (p << columns)
                    for (lo, _), p in zip(bounds, powers, strict=True)
                )
            },
            gap,
            0,
        )
    out: set[tuple[int, ...]] = set()
    left, stop = lower.fixed, (lower.fixed | lower.free) + 1
    prior = intervals = 0
    while left < stop:
        work.charge(word_cost + lower.rank_words)
        values = tuple(
            (c + a * left) // extent for c, a in zip(initial, scales, strict=True)
        )
        end = min(
            stop,
            *(
                -((c - (v + 1) * extent) // a)
                for c, a, v in zip(initial, scales, values, strict=True)
            ),
        )
        rank = lower.rank(end)
        if (rank - prior) & 1:
            key = tuple(v % (p << columns) for v, p in zip(values, powers, strict=True))
            if key in out:
                out.remove(key)
                scratch.release(nodes=mode_nodes)
            else:
                scratch.reserve(nodes=mode_nodes)
                out.add(key)
        prior, left = rank, end
        intervals += 1
    return out, gap, intervals


def settled_lucas_defect(
    exponent: int,
    cut: int,
    width: int,
    rows: tuple[int, int],
    face: MaskedFace,
    scratch: LedgerReservation,
    *,
    sector: int | None = None,
    max_work: int = 1_000_000,
) -> LucasCarryReadout:
    """Contract a settled physical phase face with a source-owned reservation.

    The exponent authenticates the settled band law (n >= cut); the face
    ranges over the physical unit coset, not over offsets from that exponent.
    Ordered row factors act from the least significant selected digit first.
    Only current arithmetic carry keys and point-pair coefficient planes live.
    """
    require_integer(cut, "settled Lucas cut", 4, 4096)
    require_integer(exponent, "settled Lucas exponent", cut)
    require_integer(width, "settled Lucas width", 1, cut)
    if (
        exponent.bit_length() > 4096
        or type(rows) is not tuple
        or len(rows) != 2
        or any(type(r) is not int or r < 0 or r.bit_length() > 4096 for r in rows)
        or rows[0] > rows[1]
        or type(face) is not MaskedFace
        or (face.fixed | face.free).bit_length() > cut - 3
    ):
        raise ValueError("invalid settled Lucas carry demand")
    if sector is not None:
        require_integer(sector, "projective point", 0, 5)
    work = _CarryWork(max_work)
    bits = cut - 3
    columns = min(bits, width)
    shared = rows[1] == rows[0] + 1
    offsets = rows[:1] if shared else rows
    span = columns + int(shared)
    # Charge the unique local carry rules and modular transport before opening.
    words = (bits + 65) // 64
    work.charge(1 + cut + width + span * len(offsets))
    work.charge(1 + span * ((3 * span + 63) // 64))
    work.charge(sum(1 + 2 * r.bit_length() * words * words for r in offsets))
    scratch.reserve(nodes=128 + 16 * (words + (3 * span + 63) // 64))
    powers = (5**span,) * len(offsets)
    multipliers = tuple(pow(5, row, 1 << (bits + 2)) for row in offsets)
    initial = tuple(
        p * ((m - 1) // 4) + (p - 1) // 4
        for p, m in zip(powers, multipliers, strict=True)
    )
    seeds = list(range(6) if sector is None else (sector,))
    for j in range(width - 1, bits - 1, -1):
        work.charge(len(seeds))
        digit = (5 // (1 << max(0, cut - j - 1))) % 5
        seeds = [_DIGITS[digit][p] for p in seeds]
    seed = tuple(1 << (7 * p) for p in seeds)
    # Each key is bounded by the initial arithmetic aperture; include the
    # tuple, dictionary entry and packed coefficient lanes conservatively.
    mode_nodes = 48 + 4 * (words + (3 * span + 63) // 64) * len(offsets)
    modes, prefix, intervals = _prefix_modes(
        initial, powers, multipliers, face, bits, columns, work, scratch, mode_nodes
    )
    work.charge(len(modes))
    scratch.reserve(nodes=mode_nodes * len(modes))
    states = dict.fromkeys(modes, seed)
    mode_count = len(modes)
    del modes
    scratch.release(nodes=mode_nodes * mode_count)
    peak = len(states)
    stages = 0
    for i in range(prefix, bits):
        if not states:
            break
        remaining = bits - i
        closing = remaining <= columns
        divisor = 10 if closing else 2
        next_powers = tuple(p // 5 if closing else p for p in powers)
        shifts = tuple(
            p * (m % (1 << remaining)) for p, m in zip(powers, multipliers, strict=True)
        )
        moduli = tuple(p << (remaining - 1) for p in next_powers)
        limb_cost = sum(
            (max(p.bit_length() + remaining, a.bit_length()) + 63) // 64
            for p, a in zip(powers, shifts, strict=True)
        )
        work.charge(limb_cost)
        choices = (0, 1) if face.free >> i & 1 else ((face.fixed >> i) & 1,)
        following: dict[tuple[int, ...], tuple[int, ...]] = {}
        for key, value in states.items():
            for x in choices:
                work.charge(3 + limb_cost + (len(seed) if closing else 0))
                pairs = tuple(
                    divmod(c + x * a, divisor) for c, a in zip(key, shifts, strict=True)
                )
                child = (
                    tuple(q % mod for (q, _), mod in zip(pairs, moduli, strict=True))
                    if remaining > 1
                    else ()
                )
                if closing:
                    a, b = (
                        (pairs[0][0] % 5, pairs[0][1] // 2)
                        if shared
                        else (pairs[0][1] // 2, pairs[1][1] // 2)
                    )
                    response = tuple(_move(v, a, b) for v in value)
                else:
                    response = value
                old = following.get(child)
                if old is not None:
                    work.charge(len(seed))
                    response = tuple(a ^ b for a, b in zip(old, response, strict=True))
                    if not any(response):
                        del following[child]
                        scratch.release(nodes=mode_nodes)
                        continue
                else:
                    scratch.reserve(nodes=mode_nodes)
                following[child] = response
        previous_size = len(states)
        states = following
        scratch.release(nodes=mode_nodes * previous_size)
        powers = next_powers
        peak = max(peak, len(states))
        stages += 1
    result = [0] * len(seed)
    for value in states.values():
        work.charge(len(seed))
        for i, word in enumerate(value):
            result[i] ^= word
    parity = sum(((v & ~_DIAGONAL).bit_count() & 1) << i for i, v in enumerate(result))
    return LucasCarryReadout(parity, prefix, intervals, stages, peak, work.used)
