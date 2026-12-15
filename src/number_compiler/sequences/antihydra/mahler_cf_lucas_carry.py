"""Settled Pow5 physical-phase Lucas defect, before suffix acquisition.

Portable adaptation of the complete Pow5 GF(2) carry donor. A phase is
u=(5**(n-cut)-1)/4 modulo 2**(cut-3), not the binary exponent n. The
opposite half sheet has the same projective digit action modulo five.
The receiver returns parity or a lifted exact count of projective point
disagreement. Neither is a chronological continuant product.
"""

from __future__ import annotations

from dataclasses import dataclass
from os import environ

from number_compiler.arithmetic.automata.lucas_rank import (
    MaskedFace,
    first_masked_coordinate,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    is_exact_object_tuple,
    require_integer,
)
from number_compiler.kernels import native_continuant_module
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger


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
    defect_counts: tuple[int, ...] | None = None
    native: bool = False
    any_count: int | None = None
    first_witness: int | None = None
    separator_joins: int = 0

    @property
    def separator_lanes(self) -> int:
        """Number of byte comparisons in the final vector contraction."""
        return 64 * self.separator_joins


class _CarryWork:
    def __init__(self, limit: int) -> None:
        self.limit = require_integer(limit, "Lucas carry work", 0, 1_000_000)
        self.used = 0
        self.separator_joins = 0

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
    *,
    exact: bool = False,
    minima: dict[tuple[int, ...], int] | None = None,
) -> tuple[dict[tuple[int, ...], int], int, int]:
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
        if minima is not None:
            minima[initial] = 0
        return {initial: 1}, 0, 0
    if not lower.free:
        work.charge(word_cost)
        scratch.reserve(nodes=mode_nodes)
        key = tuple(
            lo % (p << columns) for (lo, _), p in zip(bounds, powers, strict=True)
        )
        if minima is not None:
            minima[key] = lower.fixed
        return {key: 1}, gap, 0
    out: dict[tuple[int, ...], int] = {}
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
        mass = rank - prior
        if not exact:
            mass &= 1
        if mass:
            key = tuple(v % (p << columns) for v, p in zip(values, powers, strict=True))
            previous = out.get(key, 0)
            if exact:
                mass += previous
            else:
                mass ^= previous
            if mass:
                if not previous:
                    scratch.reserve(nodes=mode_nodes)
                out[key] = mass
                if minima is not None:
                    work.charge(lower.rank_words)
                    witness = first_masked_coordinate(lower.free, lower.fixed, left)
                    if witness is None or witness >= end:
                        raise ArithmeticError("rank interval lost its first coordinate")
                    minima[key] = min(minima.get(key, witness), witness)
            else:
                del out[key]
                scratch.release(nodes=mode_nodes)
        prior, left = rank, end
        intervals += 1
    return out, gap, intervals


def _native_receive(
    modes: dict[tuple[int, ...], int],
    prefix: int,
    bits: int,
    columns: int,
    powers: tuple[int, ...],
    multipliers: tuple[int, ...],
    face: MaskedFace,
    seeds: tuple[int, ...],
    shared: bool,
    work: _CarryWork,
    scratch: LedgerReservation,
    mode_nodes: int,
    *,
    integer: bool = False,
) -> tuple[int, int, int] | None:
    """Hand the remaining arithmetic quotient to the bounded native donor.

    The arithmetic prefix rank remains in Python (arbitrary precision).
    Native only opens a 128-bit carry boundary after the rank reduction.
    Reserve both live dictionaries and ABI copies before invoking it.
    """
    depth = bits - prefix
    free, fixed = face.free >> prefix, face.fixed >> prefix
    if (
        environ.get("NUMBER_COMPILER_ENABLE_CF_LUCAS_NATIVE", "1") != "1"
        or not modes
        or not 1 <= depth <= 64
        or (integer and face.free.bit_count() >= 64)
        or max(p.bit_length() + depth for p in powers) > 126
        or len(modes) * (1 << min(free.bit_count(), 8)) < 128
    ):
        return None
    call = getattr(
        native_continuant_module(),
        "lucas_carry_count" if integer else "lucas_carry_parity",
        None,
    )
    if not callable(call):
        return None
    remaining = work.limit - work.used
    # Every insertion needs >=4 charged units, in addition to the initial
    # modes. The free-sheet bound is independent of arithmetic collisions.
    cap = min(len(modes) << free.bit_count(), len(modes) + remaining // 4)
    if remaining < len(modes) or cap < len(modes) or cap > 1_000_000:
        return None
    reserved = 2 * cap * mode_nodes + len(modes) * (32 + 8 * len(powers))
    module = native_continuant_module()
    stream = (
        integer
        and shared
        and len(seeds) == len(modes) == 1
        and 19 <= depth <= getattr(module, "LUCAS_STREAM_DEPTH", 0)
        and columns >= depth
        and not fixed
        and free == (1 << (depth - 3)) - 1
        and multipliers == (1,)
        and next(iter(modes))[0] < powers[0]
    )
    if stream:
        call = getattr(module, "lucas_carry_stream", None)
        if not callable(call):
            return None
        # Fixed DFS stack, one native mode, ABI limbs and two SIMD faces.
        # The immutable radix alphabet is charged in full by stream_count.
        reserved = 1024 + 2 * mode_nodes
        cap = depth
    try:
        scratch.reserve(nodes=reserved)
    except BlockContextBudgetExceeded:
        return None  # no native work was opened

    def limbs(value: int) -> tuple[int, int]:
        return value & ((1 << 64) - 1), value >> 64

    try:
        result = call(
            depth,
            min(columns, depth),
            free,
            fixed,
            shared,
            seeds,
            tuple(map(limbs, powers)),
            tuple(limbs(m & ((1 << depth) - 1)) for m in multipliers),
            tuple(
                (tuple(map(limbs, key)), mass) if integer else tuple(map(limbs, key))
                for key, mass in modes.items()
            ),
            remaining,
            cap,
        )
        if not is_exact_object_tuple(result) or len(result) not in (5, 6):
            raise ValueError("invalid native Lucas response shape")
        if len(result) == 6:
            joins = result[5]
            if (
                not integer
                or not shared
                or len(seeds) != 1
                or type(joins) is not int
                or not 0 < joins <= (1 << (depth - 9) if stream else cap)
                or 64 * joins > 1 << face.free.bit_count()
            ):
                raise ValueError("foreign native Lucas separator receipt")
            work.separator_joins = joins
            result = result[:5]
        values = result[:4]
        if not is_exact_integer_tuple(values):
            raise ValueError("invalid native Lucas coefficient fields")
        parity, used, stages, peak = values
        refused = result[4]
        if (
            any(type(v) is not int or v < 0 for v in values)
            or type(refused) is not bool
            or (
                parity > 1 << face.free.bit_count()
                if integer
                else parity >= 1 << len(seeds)
            )
            or used > remaining
            or stages > depth
            or peak > cap
        ):
            raise ValueError("foreign native Lucas coefficient receipt")
        work.charge(used)
        if refused:
            raise BlockContextBudgetExceeded("native Lucas coefficient budget exceeded")
        return parity, stages, peak
    finally:
        scratch.release(nodes=reserved)


@dataclass(frozen=True, slots=True)
class _CarryCut:
    remaining: int
    closing: bool
    divisor: int
    powers: tuple[int, ...]
    shifts: tuple[int, ...]
    moduli: tuple[int, ...]
    limb_cost: int

    @classmethod
    def issue(
        cls,
        remaining: int,
        columns: int,
        powers: tuple[int, ...],
        multipliers: tuple[int, ...],
    ) -> _CarryCut:
        closing = remaining <= columns
        following = tuple(p // 5 if closing else p for p in powers)
        shifts = tuple(
            p * (m % (1 << remaining)) for p, m in zip(powers, multipliers, strict=True)
        )
        moduli = tuple(p << (remaining - 1) for p in following)
        limbs = sum(
            (max(p.bit_length() + remaining, a.bit_length()) + 63) // 64
            for p, a in zip(powers, shifts, strict=True)
        )
        return cls(
            remaining, closing, 10 if closing else 2, following, shifts, moduli, limbs
        )

    def step(
        self, key: tuple[int, ...], x: int, shared: bool
    ) -> tuple[tuple[int, ...], int, int]:
        pairs = tuple(
            divmod(c + x * a, self.divisor)
            for c, a in zip(key, self.shifts, strict=True)
        )
        child = (
            tuple(q % m for (q, _), m in zip(pairs, self.moduli, strict=True))
            if self.remaining > 1
            else ()
        )
        if not self.closing:
            return child, 0, 0
        a, b = (
            (pairs[0][0] % 5, pairs[0][1] // 2)
            if shared
            else (pairs[0][1] // 2, pairs[1][1] // 2)
        )
        return child, a, b


_ID_PERM = tuple(range(6))
_INVERSE = tuple(tuple(p.index(i) for i in range(6)) for p in _DIGITS)


def _relative_atlas() -> dict[tuple[tuple[int, ...], int, int], tuple[int, ...]]:
    # Donor's common projective gauge: E -> A E B^-1. The closure is
    # finite and independent of source depth. Verify the generated alphabet.
    group = {_ID_PERM}
    frontier = group.copy()
    while frontier:
        frontier = {
            tuple(digit[j] for j in p) for p in frontier for digit in _DIGITS
        } - group
        group.update(frontier)
    if len(group) != 60:
        raise ArithmeticError("unexpected projective carry group")
    return {
        (p, a, b): tuple(_DIGITS[a][p[j]] for j in _INVERSE[b])
        for p in group
        for a in range(5)
        for b in range(5)
    }


_RELATIVE = _relative_atlas()


def _scalar_receive(
    modes: dict[tuple[int, ...], int],
    minima: dict[tuple[int, ...], int] | None,
    prefix: int,
    bits: int,
    columns: int,
    powers: tuple[int, ...],
    multipliers: tuple[int, ...],
    face: MaskedFace,
    seed: tuple[int, ...],
    shared: bool,
    joint: bool,
    work: _CarryWork,
    scratch: LedgerReservation,
    mode_nodes: int,
) -> tuple[int, int | None, int, int]:
    """One scalar weight on each canonical carry/receiving boundary.

    Minima are readout coefficients; they never identify a boundary.
    Joint support counts a phase once, not once per differing point.
    """
    count_words = 1 + face.free.bit_count() // 64
    witness_words = (bits + 63) // 64 if minima is not None else 0
    scratch.reserve(nodes=mode_nodes * len(modes))
    states = {
        (key, seed): (mass, minima[key] if minima is not None else None)
        for key, mass in modes.items()
    }
    scratch.release(nodes=mode_nodes * len(modes))
    # Release the original dictionaries as well; their retained payload was
    # reserved by the prefix owner. Their contents are no longer needed.
    modes.clear()
    if minima is not None:
        minima.clear()
    peak, stages = len(states), 0
    total = 0
    first: int | None = None
    for i in range(prefix, bits):
        cut = _CarryCut.issue(bits - i, columns, powers, multipliers)
        work.charge(cut.limb_cost)
        choices = (0, 1) if face.free >> i & 1 else ((face.fixed >> i) & 1,)
        following: dict[
            tuple[tuple[int, ...], tuple[int, ...]], tuple[int, int | None]
        ] = {}
        for (key, point), (mass, witness) in states.items():
            for x in choices:
                work.charge(3 + cut.limb_cost + int(cut.closing) + witness_words)
                child, a, b = cut.step(key, x, shared)
                response = point
                if cut.closing:
                    response = (
                        _RELATIVE[point, a, b]
                        if joint
                        else (_DIGITS[a][point[0]], _DIGITS[b][point[1]])
                    )
                candidate = None if witness is None else witness | (x << i)
                if cut.remaining == 1:
                    if response != _ID_PERM if joint else response[0] != response[1]:
                        work.charge(count_words + witness_words)
                        total += mass
                        if candidate is not None:
                            first = (
                                candidate if first is None else min(first, candidate)
                            )
                    continue
                target = child, response
                old = following.get(target)
                if old is None:
                    scratch.reserve(nodes=mode_nodes)
                    following[target] = mass, candidate
                else:
                    work.charge(count_words + witness_words)
                    prior = old[1]
                    following[target] = (
                        old[0] + mass,
                        None
                        if candidate is None or prior is None
                        else min(prior, candidate),
                    )
        scratch.release(nodes=mode_nodes * len(states))
        states = following
        powers = cut.powers
        peak = max(peak, len(states))
        stages += 1
    return total, first, stages, peak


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
    exact_counts: bool = False,
    any_sector: bool = False,
    minimum_witness: bool = False,
) -> LucasCarryReadout:
    """Contract a settled physical phase face with a source-owned reservation.

    The exponent authenticates the settled band law (n >= cut); the face
    ranges over the physical unit coset, not over offsets from that exponent.
    Ordered row factors act from the least significant selected digit first.
    Only current arithmetic carry keys and point-pair coefficient planes live.
    In the lifted mode every lane is at most the cardinality of the input
    face. One extra bit makes addition exact (no inter-lane overflow).
    These are transient coefficient counts, not source or action identifiers.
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
    if any(type(v) is not bool for v in (exact_counts, any_sector, minimum_witness)):
        raise TypeError("coefficient selectors must be Boolean")
    if any_sector and (sector is not None or not exact_counts):
        raise ValueError("joint ANY requires exact_counts and no selected sector")
    if minimum_witness and (not exact_counts or (sector is None and not any_sector)):
        raise ValueError("minimum requires a selected or joint exact count")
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
    precision = face.free.bit_count() + 1 if exact_counts else 1
    lane_mask = (1 << precision) - 1
    coefficient_words = (36 * precision + 63) // 64
    # The lifted permutation moves entire coefficients. In parity mode
    # retain the existing six-bit column permutation, not a scalar loop.
    coefficient_cost = (36 * coefficient_words if exact_counts else 1) * len(seeds)
    merge_cost = coefficient_words * len(seeds)

    def move(value: int, a: int, b: int) -> int:
        if not exact_counts:
            return _move(value, a, b)
        return sum(
            ((value >> (precision * (6 * i + j))) & lane_mask)
            << (precision * (6 * x + y))
            for i, x in enumerate(_DIGITS[a])
            for j, y in enumerate(_DIGITS[b])
        )

    seed = tuple(1 << (7 * p * precision) for p in seeds)
    # Each key is bounded by the initial arithmetic aperture; include the
    # tuple, dictionary entry and packed coefficient lanes conservatively.
    mode_nodes = 48 + 4 * (words + (3 * span + 63) // 64) * len(offsets)
    scalar = exact_counts and (sector is not None or any_sector)
    if scalar:
        mode_nodes += 24 + 4 * ((precision + 63) // 64)
        if minimum_witness:
            mode_nodes += 16 + 8 * words
    elif exact_counts:
        mode_nodes += 4 * coefficient_words * len(seeds)
    minima: dict[tuple[int, ...], int] | None = {} if minimum_witness else None
    modes, prefix, intervals = _prefix_modes(
        initial,
        powers,
        multipliers,
        face,
        bits,
        columns,
        work,
        scratch,
        mode_nodes,
        exact=exact_counts,
        minima=minima,
    )
    work.charge(len(modes) * (1 + (precision + 63) // 64 if scalar else merge_cost))
    if scalar:
        native = (
            None
            if minimum_witness
            else _native_receive(
                modes,
                prefix,
                bits,
                columns,
                powers,
                multipliers,
                face,
                () if any_sector else tuple(seeds),
                shared,
                work,
                scratch,
                mode_nodes,
                integer=True,
            )
        )
        if native is not None:
            total, stages, peak = native
            scratch.release(nodes=mode_nodes * len(modes))
            first = None
        else:
            total, first, stages, peak = _scalar_receive(
                modes,
                minima,
                prefix,
                bits,
                columns,
                powers,
                multipliers,
                face,
                _ID_PERM if any_sector else (seeds[0], seeds[0]),
                shared,
                any_sector,
                work,
                scratch,
                mode_nodes,
            )
        if total > 1 << face.free.bit_count() or (
            minimum_witness and bool(total) != (first is not None)
        ):
            raise ArithmeticError("scalar carry coefficient escaped its source face")
        return LucasCarryReadout(
            total & 1,
            prefix,
            intervals,
            stages,
            peak,
            work.used,
            None if any_sector else (total,),
            native is not None,
            total if any_sector else None,
            first,
            work.separator_joins,
        )
    if not exact_counts:
        native = _native_receive(
            modes,
            prefix,
            bits,
            columns,
            powers,
            multipliers,
            face,
            tuple(seeds),
            shared,
            work,
            scratch,
            mode_nodes,
        )
        if native is not None:
            parity, stages, peak = native
            scratch.release(nodes=mode_nodes * len(modes))
            return LucasCarryReadout(
                parity, prefix, intervals, stages, peak, work.used, native=True
            )
    scratch.reserve(nodes=mode_nodes * len(modes))
    states = {
        key: tuple(mass * v for v in seed) if exact_counts else seed
        for key, mass in modes.items()
    }
    mode_count = len(modes)
    del modes
    scratch.release(nodes=mode_nodes * mode_count)
    peak = len(states)
    stages = 0
    for i in range(prefix, bits):
        if not states:
            break
        column = _CarryCut.issue(bits - i, columns, powers, multipliers)
        work.charge(column.limb_cost)
        choices = (0, 1) if face.free >> i & 1 else ((face.fixed >> i) & 1,)
        following: dict[tuple[int, ...], tuple[int, ...]] = {}
        for key, value in states.items():
            for x in choices:
                work.charge(
                    3 + column.limb_cost + (coefficient_cost if column.closing else 0)
                )
                child, a, b = column.step(key, x, shared)
                if column.closing:
                    response = tuple(move(v, a, b) for v in value)
                else:
                    response = value
                old = following.get(child)
                if old is not None:
                    work.charge(merge_cost)
                    response = tuple(
                        (a + b if exact_counts else a ^ b)
                        for a, b in zip(old, response, strict=True)
                    )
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
        powers = column.powers
        peak = max(peak, len(states))
        stages += 1
    result = [0] * len(seed)
    for value in states.values():
        work.charge(merge_cost)
        for i, word in enumerate(value):
            result[i] = result[i] + word if exact_counts else result[i] ^ word
    counts = None
    if exact_counts:
        work.charge(coefficient_cost)
        total = 1 << face.free.bit_count()
        values = [
            tuple((word >> (precision * j)) & lane_mask for j in range(36))
            for word in result
        ]
        if any(sum(row) != total for row in values):
            raise ArithmeticError("lifted carry coefficient mass did not close")
        counts = tuple(total - sum(row[7 * j] for j in range(6)) for row in values)
        parity = sum((count & 1) << i for i, count in enumerate(counts))
    else:
        parity = sum(
            ((v & ~_DIAGONAL).bit_count() & 1) << i for i, v in enumerate(result)
        )
    return LucasCarryReadout(parity, prefix, intervals, stages, peak, work.used, counts)


@dataclass(frozen=True, slots=True)
class LucasPeriodReadout:
    """Primitive exponent period of the settled F5 projective row action."""

    period: int
    rejected_shift: int | None
    first_witness: int | None
    work: int
    checks: int
    peak_modes: int


def settled_lucas_period(
    exponent: int,
    cut: int,
    width: int,
    ledger: ResourceLedger,
    *,
    max_work: int = 1_000_000,
    minimum_witness: bool = True,
) -> LucasPeriodReadout:
    """Descend the known dyadic return using exact joint defect support.

    The physical full period is 2**(cut-2). Its opposite half sheet adds
    5*10**(cut-1) modulo 10**cut, so only the high digit changes by five:
    its F5 projective letter is unchanged. All exponent phases modulo
    the resulting 2**(cut-3) period map bijectively to u. Every divisor
    is dyadic. A nonempty joint defect at half a certified period proves
    primitivity; a zero parity does not. This is NOT the period of a
    chronological matrix product, nor a higher-five-adic return theorem.
    """
    require_integer(cut, "settled Lucas cut", 4, 4096)
    require_integer(exponent, "settled Lucas exponent", cut)
    require_integer(width, "settled Lucas width", 1, cut)
    if type(ledger) is not ResourceLedger or type(minimum_witness) is not bool:
        raise TypeError(
            "period contraction requires the live ledger and Boolean witness selector"
        )
    if exponent.bit_length() > 4096:
        raise ValueError("settled Lucas exponent exceeds coordinate aperture")
    budget = _CarryWork(max_work)
    budget.charge(1 + cut)
    period = 1 << (cut - 3)
    checks = peak = 0
    owner = ledger.register(f"CF-LUCAS-period-{ledger.owner_count}", "observer-scratch")
    try:
        with LedgerReservation(ledger, owner) as outer:
            outer.reserve(nodes=64 + 8 * ((cut + 63) // 64))
            face = MaskedFace(period - 1)

            def read(shift: int, witness: bool) -> LucasCarryReadout:
                with LedgerReservation(ledger, owner) as scratch:
                    result = settled_lucas_defect(
                        exponent,
                        cut,
                        width,
                        (0, shift),
                        face,
                        scratch,
                        exact_counts=True,
                        any_sector=True,
                        minimum_witness=witness,
                        max_work=budget.limit - budget.used,
                    )
                budget.charge(result.work)
                return result

            while period > 1:
                shift = period // 2
                result = read(shift, False)
                checks += 1
                peak = max(peak, result.peak_modes)
                if result.any_count is None:
                    raise ArithmeticError("period contraction lost joint support")
                if result.any_count:
                    first = None
                    if minimum_witness:
                        witness = read(shift, True)
                        peak = max(peak, witness.peak_modes)
                        if (
                            witness.any_count != result.any_count
                            or witness.first_witness is None
                        ):
                            raise ArithmeticError(
                                "period witness disagrees with joint count"
                            )
                        first = witness.first_witness
                    return LucasPeriodReadout(
                        period, shift, first, budget.used, checks, peak
                    )
                period = shift
            return LucasPeriodReadout(1, None, None, budget.used, checks, peak)
    finally:
        ledger.mark_disposed(owner)
