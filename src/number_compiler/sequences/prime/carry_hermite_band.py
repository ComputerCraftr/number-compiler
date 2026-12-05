"""Guarded hexadecimal carry/Cartier action and selected Hasse contraction.

Coordinates are multiplier quotients z with a=15*z+s, not prime ranks.
The wheel language is supplied by the existing authenticated source owner.
No prime labels, physical rows, or derivative towers are constructed here.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from functools import lru_cache
from math import gcd
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.input_validation import is_exact_integer_tuple
from number_compiler.arithmetic.fields.morphism_core import binary_power
from number_compiler.resources.metric_keys import prime as _prime_keys
from number_compiler.resources.owned_memo import LedgerReservation
from number_compiler.sequences.prime import balanced_count

if TYPE_CHECKING:
    from number_compiler.sequences.prime.coprime_rank import CoprimeRankDAG

UNITS = (1, 2, 4, 7, 8, 11, 13, 14)
MAX_PHASE = 2310
MAX_NATIVE_STATES = 1_000_000
STD = tuple(range(15, 0, -1))
SWAP = tuple(14 if d == 1 else 1 if d == 14 else d for d in STD)
EDGES = (
    (15, 1, 1),
    (1, 13, 1),
    (2, 14, 1),
    (14, 0, 1),
    (15, 14, -1),
    (14, 13, -1),
    (2, 1, -1),
    (1, 0, -1),
)
ODD = (1, 1, 1, 3, 3, 7, 7, 1)


def _rk(s: int, d: int) -> tuple[int, int]:
    if not d:
        return 0, 0
    r = 1 + (s * d - 1) % 15
    return r, (s * d - r) // 15


@dataclass(frozen=True, slots=True)
class CarryMorph:
    transitions: tuple[tuple[int, ...], ...]
    raw: tuple[tuple[tuple[int, ...], ...], ...]
    normalized: tuple[tuple[tuple[int, ...], ...], ...]
    tail: tuple[tuple[int, ...], ...]


@lru_cache(maxsize=8)
def carry_morph(s: int) -> CarryMorph:
    """Fixed all-inlet quotient; cache indexed only by eight unit residues."""
    if type(s) is not int or s not in UNITS:
        raise ValueError("hexadecimal carry requires a unit modulo 15")
    rs = tuple(_rk(s, d)[0] for _e, d, _sgn in EDGES)
    slopes = tuple(e - d for e, d, _sgn in EDGES)
    initial = tuple(_rk(s, e)[1] - _rk(s, d)[1] for e, d, _sgn in EDGES)
    states = [initial]
    ids = {initial: 0}
    tr: list[tuple[int, ...]] = []
    raw: list[tuple[tuple[int, ...], ...]] = []
    for state in states:
        tt: list[int] = []
        oo: list[tuple[int, ...]] = []
        for t in range(16):
            values = tuple(
                r + k * t + c for r, k, c in zip(rs, slopes, state, strict=True)
            )
            nxt = tuple(v // 16 for v in values)
            if nxt not in ids:
                if len(states) >= 64:
                    raise RuntimeError(
                        "hexadecimal carry closure exceeded its proved bound"
                    )
                ids[nxt] = len(states)
                states.append(nxt)
            tt.append(ids[nxt])
            out = [0] * 16
            for v, (_e, _d, sgn), r in zip(values, EDGES, rs, strict=True):
                out[v % 16] += sgn
                out[r] -= sgn
            oo.append(tuple(out))
        tr.append(tuple(tt))
        raw.append(tuple(oo))
    tail: list[tuple[int, ...]] = []
    for c in range(len(states)):
        next_index = tr[c][0]
        end = tr[next_index][0]
        if any(states[end]):
            raise RuntimeError("hexadecimal carry outlet did not saturate")
        tail.append(
            tuple(a + b for a, b in zip(raw[c][0], raw[next_index][0], strict=True))
        )
    normalized = tuple(
        tuple(
            tuple(
                v + z - y
                for v, z, y in zip(raw[c][t], tail[tr[c][t]], tail[c], strict=True)
            )
            for t in range(16)
        )
        for c in range(len(states))
    )
    return CarryMorph(tuple(tr), tuple(raw), normalized, tuple(tail))


def carry_defect(s: int, z: int) -> tuple[int, ...]:
    if type(z) is not int or z < 0:
        raise ValueError("invalid multiplier quotient")
    m = carry_morph(s)
    c = 0
    out = list(m.tail[0])
    while z:
        z, t = divmod(z, 16)
        out = [a + b for a, b in zip(out, m.normalized[c][t], strict=True)]
        c = m.transitions[c][t]
    return tuple(out)


@dataclass(frozen=True, slots=True)
class GuardedSwap:
    """Output-to-input permutation, signed translation, exact inlet guard."""

    perm: tuple[int, ...]
    defect: tuple[int, ...]
    guard: tuple[int, ...]

    def then(self, other: GuardedSwap) -> GuardedSwap:
        g = list(self.guard)
        for i, k in enumerate(self.perm):
            g[k] = max(g[k], other.guard[i] - self.defect[i])
        return GuardedSwap(
            tuple(self.perm[k] for k in other.perm),
            tuple(self.defect[k] + other.defect[i] for i, k in enumerate(other.perm)),
            tuple(g),
        )

    def power(self, n: int) -> GuardedSwap:
        if type(n) is not int or n < 0:
            raise ValueError("invalid morphism exponent")
        identity = GuardedSwap(tuple(range(15)), (0,) * 15, (0,) * 15)
        return binary_power(self, n, identity=identity, compose=GuardedSwap.then).value

    def apply(self, h: tuple[int, ...]) -> tuple[int, ...]:
        if len(h) != 15 or any(
            type(v) is not int or v < g for v, g in zip(h, self.guard, strict=True)
        ):
            raise ValueError("outside saturated carry guard")
        return tuple(h[k] + self.defect[i] for i, k in enumerate(self.perm))


def swap_action(a: int) -> GuardedSwap:
    if type(a) is not int or a < 1 or gcd(a, 15) != 1:
        raise ValueError("invalid hexadecimal swap multiplier")
    z, s = divmod(a, 15)
    g = [0] * 15
    perm = [0] * 15
    e = 0
    for d in SWAP:
        r, k = _rk(s, d)
        delta = (e - d) * z + _rk(s, e)[1] - k
        need = max(1, 1 + (-15 * delta + r - 1) // r)
        if r < 15:
            need = max(need, (15 * delta - r) // (15 - r) + 1)
        elif 15 * delta >= r:
            raise ValueError("non-saturating top run")
        # ceil(log_16(need)), at least one nonempty digit run
        L = max(1, ((need - 1).bit_length() + 3) // 4)
        original = 14 if d == 1 else 1 if d == 14 else d
        g[original - 1] = L
        perm[r - 1] = original - 1
        e = d
    return GuardedSwap(tuple(perm), carry_defect(s, z)[1:], tuple(g))


def carry_cut(s: int, z: int, t: int) -> tuple[int, ...]:
    """Closed reciprocal moving cut, no preceding carry replay."""
    if s not in UNITS or min(z, t) < 0:
        raise ValueError("invalid reciprocal cut")
    # If the requested cut is beyond the finite input plus two zero flush
    # digits, every carry is saturated. Avoid enormous shifts in that case.
    if t >= (z.bit_length() + 3) // 4 + 2:
        return (0,) * len(EDGES)
    B = 16**t
    low = z % B
    return tuple(
        (_rk(s, d)[0] * ((B - 1) // 15) + (e - d) * low + _rk(s, e)[1] - _rk(s, d)[1])
        // B
        for e, d, _ in EDGES
    )


def _bin(
    jd: int, jp: int, first: bool, sigma: int, br: int, qp: int, up: int, t: int
) -> tuple[int, int, int, int]:
    u = 0
    w = 1
    for k in range(4):
        x = ((t >> k) & 1) - ((jd >> k) & 1) - br
        u |= (x & 1) << k
        br = int(x < 0)
        if br:
            w = 2 * w % 8
    a, b, c = qp + (t << 2), jp + (jd << 2), up + (u << 2)
    for k in range(2 if first else 0, 4):
        w = w * ODD[(a >> k) & 7] * ODD[(b >> k) & 7] * ODD[(c >> k) & 7] % 8
    if first and sigma == -1 and u & 1:
        w = -w % 8
    return br, t >> 2, u >> 2, w


def _flush(qp: int, jp: int, up: int) -> int:
    return ODD[qp] * ODD[jp] * ODD[up] * ODD[qp >> 1] * ODD[jp >> 1] * ODD[up >> 1] % 8


def _digits(n: int, L: int) -> bytes:
    data = n.to_bytes((L + 1) // 2, "little")
    return bytes(v for byte in data for v in (byte & 15, byte >> 4))[:L]


def _portable_prefix(
    rank: CoprimeRankDAG,
    m: CarryMorph,
    d: int,
    upper: bytes,
    jets: bytes,
    mask: bytes,
    sigma: int,
    signed: bool,
    limit: int,
    reservation: LedgerReservation,
) -> tuple[int, int, int, int, int]:
    """Same symbolic digit transfer as native; no input value enumeration."""
    tail = m.tail[0][d]
    cur = {
        (0, 0, 0, 0, 0, 0): ((-1 if tail & 1 else 1) % 8, 0)
        if signed
        else (1, tail % 8)
    }
    reservation.reserve(entries=1, nodes=8)
    peak = 1
    transitions = groups = layers = 0
    power = 1 % len(mask)
    jp = 0
    for k, (bd, jd) in enumerate(zip(upper, jets, strict=True)):
        rank.charge_many(512)
        table = {
            (br, qp, up, t): _bin(jd, jp, k == 0, sigma, br, qp, up, t)
            for br in range(2)
            for qp in range(4)
            for up in range(4)
            for t in range(16)
        }
        nxt: dict[tuple[int, int, int, int, int, int], tuple[int, int]] = {}
        for (c, br, qp, up, ub, r), (mass, acc) in cur.items():
            rank.charge_many(16)
            transitions += 16
            groups += 1
            for t in range(16):
                nb, nq, nu, w = table[br, qp, up, t]
                v = m.normalized[c][t][d]
                mm = w * mass * ((-1 if v & 1 else 1) if signed else 1) % 8
                aa = 0 if signed else w * (acc + mass * v) % 8
                if not mm and not aa:
                    continue
                key = (
                    m.transitions[c][t],
                    nb,
                    nq,
                    nu,
                    int(bd - t - ub < 0),
                    (r + power * t) % len(mask),
                )
                if key not in nxt:
                    if len(cur) + len(nxt) >= limit:
                        raise ValueError(
                            "prime state budget exceeded (--max-prime-states)"
                        )
                    reservation.reserve(entries=1, nodes=8)
                    peak = max(peak, len(cur) + len(nxt) + 1)
                x, y = nxt.get(key, (0, 0))
                nxt[key] = ((x + mm) % 8, (y + aa) % 8)
        reservation.release(entries=len(cur), nodes=8 * len(cur))
        cur.clear()
        cur = {key: v for key, v in nxt.items() if any(v)}
        removed = len(nxt) - len(cur)
        reservation.release(entries=removed, nodes=8 * removed)
        jp = jd >> 2
        power = power * 16 % len(mask)
        layers += 1
        if not cur:
            break
    rank.charge_many(len(cur))
    ans = (
        sum(
            mask[r] * (mass if signed else acc) * _flush(qp, jp, up)
            for (_c, br, qp, up, ub, r), (mass, acc) in cur.items()
            if not br and not ub and mask[r]
        )
        % 8
    )
    return ans, peak, transitions, layers, groups


def weighted_prefix(
    rank: CoprimeRankDAG,
    s: int,
    d: int,
    N: int,
    j: int,
    sigma: int,
    signed: bool,
    mask: bytes,
    *,
    portable: bool = False,
    _constant: bool = False,
) -> int:
    if (
        type(N) is not int
        or type(j) is not int
        or N < 0
        or j < 0
        or s not in UNITS
        or type(d) is not int
        or not 1 <= d <= 15
        or sigma not in (-1, 1)
        or type(signed) is not bool
        or not 1 <= len(mask) <= MAX_PHASE
    ):
        raise ValueError("invalid guarded Hermite demand")
    if j >= N:
        return 0
    L = max(1, ((N - 1).bit_length() + 3) // 4)
    # Fixed state alphabet, masks and digit inputs are charged before opening.
    rank.charge_many(2 * L + 64 * 16, len(mask) + L * 8)
    if _constant:
        zero = (0,) * 16
        m = CarryMorph(((0,) * 16,), ((zero,) * 16,), ((zero,) * 16,), ((1,) * 16,))
    else:
        m = carry_morph(s)
    upper, jets = _digits(N - 1, L), _digits(j, L)
    live = rank.ledger.entries - rank.factor_count
    limit = (
        MAX_NATIVE_STATES
        if rank.max_states is None
        else min(MAX_NATIVE_STATES, rank.max_states - live)
    )
    if limit < 1:
        raise ValueError("prime state budget exceeded (--max-prime-states)")
    owner = rank.ledger.register(
        f"prime.hermite-{rank.ledger.owner_count}", "bounded digit action scratch"
    )
    try:
        with LedgerReservation(rank.ledger, owner) as reservation:
            # Bounded table plus mask/digit buffers; the frontier is reserved
            # independently. It is never retained after the demand returns.
            reservation.reserve(nodes=64 * 16 * 3 + 512 * 4 + len(mask) + 2 * L)
            kernel = None if portable else balanced_count.load_kernel()
            native: (
                Callable[
                    [bytes, bytes, bytes, bytes, bytes, int, int, bool, bool, int, int],
                    object,
                ]
                | None
            ) = getattr(kernel, "hermite_band", None)
            if native is not None:
                work = (
                    (1 << 64) - 1
                    if rank.max_work is None
                    else min((1 << 64) - 1, rank.max_work - rank.work)
                )
                reservation.reserve(entries=limit, nodes=8 * limit)
                reply = native(
                    bytes(x for row in m.transitions for x in row),
                    bytes(v[d] % 8 for row in m.normalized for v in row),
                    upper,
                    jets,
                    mask,
                    m.tail[0][d] % 8,
                    sigma,
                    signed,
                    False,
                    work,
                    limit,
                )
                if not is_exact_integer_tuple(reply) or len(reply) != 8:
                    raise RuntimeError("invalid native Hermite response")
                status, ans, spent, peak, transitions, layers, groups, isa = reply
                if not (
                    0 <= spent <= work
                    and 0 <= peak <= limit
                    and 0 <= ans < 8
                    and isa in (0, 1, 2)
                    and status in range(5)
                ):
                    raise RuntimeError("invalid native Hermite accounting")
                rank.charge_many(spent, spent * 16)
                if status:
                    if status == 1:
                        raise ValueError(
                            "prime work budget exceeded (--max-prime-work)"
                        )
                    if status == 2:
                        raise ValueError(
                            "prime state budget exceeded (--max-prime-states)"
                        )
                    raise RuntimeError("native Hermite invariant failed")
                rank.ledger.bump(_prime_keys.PRIME_SPATIAL_HERMITE_NATIVE_BANDS)
                if isa:
                    rank.ledger.bump(
                        _prime_keys.PRIME_SPATIAL_HERMITE_SIMD_GROUPS, groups
                    )
            else:
                ans, peak, transitions, layers, groups = _portable_prefix(
                    rank, m, d, upper, jets, mask, sigma, signed, limit, reservation
                )
                rank.ledger.bump(_prime_keys.PRIME_SPATIAL_HERMITE_PORTABLE_BANDS)
            rank.ledger.bump(_prime_keys.PRIME_SPATIAL_HERMITE_DIGIT_LAYERS, layers)
            rank.ledger.bump(
                _prime_keys.PRIME_SPATIAL_HERMITE_DIGIT_TRANSITIONS, transitions
            )
            rank.ledger.bump(_prime_keys.PRIME_SPATIAL_HERMITE_FRONTIER_PEAK_SUM, peak)
            return ans
    finally:
        rank.ledger.mark_disposed(owner)


def wheel_hermite(
    rank: CoprimeRankDAG,
    W: int,
    fresh: int,
    forbidden: tuple[int, ...],
    start: int,
    width: int,
    phase: int,
    s: int,
    d: int,
    j: int,
    sigma: int = 1,
    signed: bool = False,
    *,
    portable: bool = False,
) -> int:
    """Hasse demand on the *actual* admitted wheel survivor language.

    Values are a in (start,start+width] with gcd(a,W)=1 and
    (a-start+phase) mod fresh not forbidden, a=15*z+s. No prime assumption
    is made beyond the caller's separate source-coverage theorem.
    """
    if (
        min(start, width, j) < 0
        or s not in UNITS
        or d not in range(1, 16)
        or sigma not in (-1, 1)
    ):
        raise ValueError("invalid wheel Hermite request")
    period = W * fresh // gcd(W * fresh, 15)
    if period > MAX_PHASE:
        raise ValueError("wheel Hermite phase quotient exceeds bounded admission")
    lo = max(0, (start - s) // 15 + 1)
    hi = max(lo, (start + width - s) // 15 + 1)
    if j >= hi or lo == hi:
        return 0
    rank.charge_many(period, period * (W.bit_length() + fresh.bit_length()))
    mask = bytes(
        int(
            gcd(15 * r + s, W) == 1
            and (15 * r + s - start + phase) % fresh not in forbidden
        )
        for r in range(period)
    )
    if not any(mask):
        return 0
    high = weighted_prefix(rank, s, d, hi, j, sigma, signed, mask, portable=portable)
    low = weighted_prefix(rank, s, d, lo, j, sigma, signed, mask, portable=portable)
    return (high - low) % 8


def selected_point(s: int, d: int, z: int, j: int, sigma: int, signed: bool) -> int:
    """One bounded descriptor exception; use digit weights, not huge comb."""
    if z < j:
        return 0
    L = max(1, (z.bit_length() + 3) // 4)
    br = qp = up = jp = 0
    w = 1
    for k, (td, jd) in enumerate(zip(_digits(z, L), _digits(j, L), strict=True)):
        br, qp, up, v = _bin(jd, jp, k == 0, sigma, br, qp, up, td)
        w = w * v % 8
        jp = jd >> 2
    if br:
        return 0
    e = carry_defect(s, z)[d]
    return w * _flush(qp, jp, up) * ((-1 if e & 1 else 1) if signed else e) % 8


@dataclass(frozen=True, slots=True)
class CarryWordAction:
    """All-inlet unweighted transport. Not an ID for higher Hermite moments.

    Geometry is exact. Only the actual signed histogram translation is
    retained; a powered action has no per-copy history or packed word.
    """

    residue: int
    width: int
    outlets: tuple[int, ...]
    emissions: tuple[tuple[int, ...], ...]

    def then(self, after: CarryWordAction) -> CarryWordAction:
        if self.residue != after.residue:
            raise ValueError("different reciprocal carry sheets")
        return CarryWordAction(
            self.residue,
            self.width + after.width,
            tuple(after.outlets[c] for c in self.outlets),
            tuple(
                tuple(
                    a + b
                    for a, b in zip(self.emissions[i], after.emissions[c], strict=True)
                )
                for i, c in enumerate(self.outlets)
            ),
        )

    def power(self, n: int) -> CarryWordAction:
        if type(n) is not int or n < 0:
            raise ValueError("invalid spatial morphism exponent")
        K = len(self.outlets)
        identity = CarryWordAction(self.residue, 0, tuple(range(K)), ((0,) * 16,) * K)
        return binary_power(
            self, n, identity=identity, compose=CarryWordAction.then
        ).value

    def defect(self, inlet: int = 0) -> tuple[int, ...]:
        return tuple(
            a + b
            for a, b in zip(
                self.emissions[inlet],
                carry_morph(self.residue).tail[self.outlets[inlet]],
                strict=True,
            )
        )


def word_action(s: int, word: tuple[int, ...]) -> CarryWordAction:
    """Compile a bounded literal motif once, for all carry inlets."""
    if (
        type(word) is not tuple
        or len(word) > MAX_PHASE
        or any(type(t) is not int or not 0 <= t < 16 for t in word)
    ):
        raise ValueError("invalid bounded spatial word")
    m = carry_morph(s)
    K = len(m.transitions)
    out = CarryWordAction(s, 0, tuple(range(K)), ((0,) * 16,) * K)
    for t in word:
        out = out.then(
            CarryWordAction(
                s,
                1,
                tuple(row[t] for row in m.transitions),
                tuple(row[t] for row in m.raw),
            )
        )
    return out


def _weight(t: int, j: int, sigma: int) -> int:
    if t < j:
        return 0
    L = max(1, (t.bit_length() + 3) // 4)
    br = qp = up = jp = 0
    w = 1
    for k, (td, jd) in enumerate(zip(_digits(t, L), _digits(j, L), strict=True)):
        br, qp, up, v = _bin(jd, jp, k == 0, sigma, br, qp, up, td)
        w = w * v % 8
        jp = jd >> 2
    return w * _flush(qp, jp, up) % 8 if not br else 0


def spatial_word_hermite(
    rank: CoprimeRankDAG,
    s: int,
    d: int,
    word: tuple[int, ...],
    copies: int,
    j: int,
    sigma: int = 1,
    *,
    portable: bool = False,
) -> int:
    """Selected raw-emission moment of a powered spatial motif.

    Compose the all-inlet word transport, then contract the *bounded state
    cycle*, not the word occurrences. Its constant periodic coefficient
    channel uses exactly the same native/portable Hermite digit terminal as
    the reciprocal wheel language. The two real outlet flushes are retained.
    """
    if (
        type(word) is not tuple
        or not word
        or len(word) > MAX_PHASE
        or any(type(t) is not int or not 0 <= t < 16 for t in word)
        or type(copies) is not int
        or copies < 0
        or type(j) is not int
        or j < 0
        or type(d) is not int
        or not 1 <= d <= 15
        or sigma not in (-1, 1)
        or s not in UNITS
    ):
        raise ValueError("invalid powered spatial Hermite demand")
    width = len(word) * copies
    if j >= width + 2:
        return 0
    # Work is bounded by the local motif and number of actual carry states.
    rank.charge_many(64 * 16 + 64 * len(word))
    m = carry_morph(s)
    states: list[int] = []
    blocks: list[tuple[int, ...]] = []
    seen: dict[int, int] = {}
    c = 0
    while c not in seen:
        seen[c] = len(states)
        states.append(c)
        out: list[int] = []
        for t in word:
            out.append(m.raw[c][t][d])
            c = m.transitions[c][t]
        blocks.append(tuple(out))
    mu = seen[c]
    period = len(states) - mu
    w = len(word)
    if period * w > MAX_PHASE:
        raise ValueError(
            "spatial word Hermite phase quotient exceeds bounded admission"
        )
    end = states[copies if copies < len(states) else mu + (copies - mu) % period]
    start = min(copies, mu)
    ans = 0
    for i in range(start):
        for t, v in enumerate(blocks[i]):
            rank.charge_many(1 + max(1, (i * w + t).bit_length() // 4))
            ans += v * _weight(i * w + t, j, sigma)
    if copies > mu:
        lo = mu * w
        hi = width
        pattern = tuple(v for block in blocks[mu:] for v in block)
        P = len(pattern)
        mask = bytes(pattern[(r - lo) % P] % 8 for r in range(P))
        ans += weighted_prefix(
            rank, s, d, hi, j, sigma, False, mask, portable=portable, _constant=True
        )
        ans -= weighted_prefix(
            rank, s, d, lo, j, sigma, False, mask, portable=portable, _constant=True
        )
    for t in range(2):
        rank.charge_many(1 + max(1, (width + t).bit_length() // 4))
        ans += m.raw[end][0][d] * _weight(width + t, j, sigma)
        end = m.transitions[end][0]
    rank.ledger.bump(_prime_keys.PRIME_SPATIAL_HERMITE_POWERED_WORDS)
    rank.ledger.bump(_prime_keys.PRIME_SPATIAL_HERMITE_LOCAL_BLOCKS, len(blocks))
    return ans % 8
