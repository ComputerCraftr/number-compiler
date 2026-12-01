"""Guarded affine Cartier observations of the coupled centered 3/5/15 action.

No chronological carry word is issued. The Boolean first-hit and weighted
mod-eight Hermite consumers have different terminal algebras: a zero Hermite
residue is NOT a nonexistence certificate. Source admission is the caller's
responsibility; demand-local scratch is reserved before publishing states.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True, slots=True, order=True)
class CarryBit:
    """Exact observable function q -> high bit of a + b*q modulo m.

    Constant functions have m=1; otherwise b is odd and the reflection
    x -> m/2-1-x is factored out. No time extent belongs to the identity.
    """

    m: int
    a: int
    b: int

    @classmethod
    def affine(cls, m: int, a: int, b: int) -> CarryBit:
        a, b = a % m, b % m
        if not b:
            return cls(1, int(a >= m // 2), 0)
        d = b & -b
        m, a, b = m // d, a // d, b // d
        a, b = min((a, b), ((m // 2 - 1 - a) % m, -b % m))
        return cls(m, a, b)

    def at(self, q: int) -> int:
        return (
            self.a
            if self.m == 1
            else int((self.a + self.b * q) % self.m >= self.m // 2)
        )

    def section(self, r: int) -> CarryBit:
        return (
            self
            if self.m == 1
            else self.affine(self.m, self.a + r * self.b, 2 * self.b)
        )

    def complement(self) -> CarryBit:
        if self.m == 1:
            return CarryBit(1, 1 - self.a, 0)
        return self.affine(self.m, self.a + self.m // 2, self.b)


def affine_guard(width: int, stride_log: int) -> bool:
    return stride_log >= 1 and width <= 2 * (stride_log + 2)


class _CoupledStride:
    """Request-local unit powers for one dyadic ring and exponent stride."""

    __slots__ = ("_width", "_stride_log", "_three", "_five", "_fifteen")

    def __init__(self, width: int, stride_log: int) -> None:
        self._width = width
        self._stride_log = stride_log
        self._three: int | None = None
        self._five: int | None = None
        self._fifteen: int | None = None

    @property
    def width(self) -> int:
        return self._width

    @property
    def stride_log(self) -> int:
        return self._stride_log

    def multiplier(self, base: int) -> int:
        if base == 3:
            if self._three is None:
                self._three = self._acquire(base)
            return self._three
        if base == 5:
            if self._five is None:
                self._five = self._acquire(base)
            return self._five
        if base == 15:
            if self._fifteen is None:
                if self._three is not None and self._five is not None:
                    self._fifteen = self._three * self._five % (1 << self.width)
                else:
                    self._fifteen = self._acquire(base)
            return self._fifteen
        raise ValueError("unsupported coupled carry multiplier")

    def _acquire(self, base: int) -> int:
        if self.stride_log >= 1 and self.stride_log + 2 >= self.width:
            return 1
        return pow(base, 1 << self.stride_log, 1 << self.width)


def coupled_bits(
    source: int,
    demands: tuple[tuple[int, int], ...],
    start: int,
    stride_log: int,
    *,
    stride: _CoupledStride | None = None,
) -> tuple[CarryBit, ...]:
    """Reduced odd inlet, reduced carry cuts, common exponent section.

    Ports 0/1/2/3 are corrected 3, homogeneous 3/5/15. Port 4 is the
    staged 5-after-3 wrap parity; it pulls back to XOR of ports 1 and 3.
    Ports 5/6/7 are homogeneous output digits of 3/5/15, respectively.
    They pull back to the corresponding carry XOR the source column.
    The active corrected carry differs by one on the admitted all-odd span.
    Carry cuts <=0 and output digits below 0 are zero in the reduced ring.
    """
    width = max((cut + 1 for _, cut in demands), default=1)
    if not affine_guard(width, stride_log):
        raise ValueError("carry Cartier section is outside the affine precision guard")
    modulus = 1 << max(1, width)
    if stride is None:
        stride = _CoupledStride(width, stride_log)
    elif stride.width != width or stride.stride_log != stride_log:
        raise ValueError("coupled stride belongs to another ring or exponent")
    active_ports = {
        p
        for port, cut in demands
        if cut > 0
        for p in ((1, 3) if port == 4 else (port - 4 if port >= 5 else port,))
    }
    needs_three = bool(active_ports & {0, 1})
    needs_five = 2 in active_ports
    needs_fifteen = 3 in active_ports
    a3 = pow(3, start, modulus) if start and needs_three else 1
    a5 = pow(5, start, modulus) if start and needs_five else 1
    h3 = stride.multiplier(3) if needs_three else 1
    h5 = stride.multiplier(5) if needs_five else 1
    a15 = 1
    if needs_fifteen and start:
        a15 = (
            a3 * a5 % modulus if needs_three and needs_five else pow(15, start, modulus)
        )
    h15 = stride.multiplier(15) if needs_fifteen else 1
    bases = (a3, a3, a5, a15)
    steps = (h3, h3, h5, h15)
    out: list[CarryBit] = []
    for port, cut in demands:
        digit = port >= 5
        if cut <= 0:
            out.append(CarryBit(1, int(digit and cut == 0 and bool(source & 1)), 0))
            continue
        low = source & ((1 << cut) - 1)
        for p in (1, 3) if port == 4 else (port - 4 if digit else port,):
            a = bases[p] * low
            bit = CarryBit.affine(1 << (cut + 1), a, a * (steps[p] - 1))
            flip = p == 0 or (digit and bool((source >> cut) & 1))
            out.append(bit.complement() if flip else bit)
    return tuple(out)


class _Scratch:
    """Budget semantic demand states, not phase occurrences; reserve before insertion."""

    def __init__(
        self,
        actions: tuple[CarryBit, ...],
        max_states: int,
        reserve_bits: Callable[[int], None],
        extra: int = 0,
    ) -> None:
        self.limit = max_states
        self.reserve = reserve_bits
        self.unit = 16 * (
            256 + extra + sum(128 + 3 * a.m.bit_length() for a in actions)
        )
        self.states = 0
        # Reserve a bounded initial batch of query-local nodes; the state
        # limit remains exact. No occurrence extent determines the reserve.
        self.capacity = min(max_states, 4)
        self.reserve(self.unit * (self.capacity + 5))

    def admit(self) -> None:
        if self.states >= self.limit:
            raise ValueError(
                "future carry phase budget exceeded (Cartier demand states)"
            )
        if self.states == self.capacity:
            self.capacity = min(self.limit, 2 * self.capacity)
            self.reserve(self.unit * (self.capacity + 5))
        self.states += 1


def _conjunction(actions: tuple[CarryBit, ...]) -> tuple[CarryBit, ...] | None:
    """All-zero predicate: drop true constants, reject contradictions."""
    unique = set(actions)
    if CarryBit(1, 1, 0) in unique or any(a.complement() in unique for a in unique):
        return None
    unique.discard(CarryBit(1, 0, 0))
    return tuple(sorted(unique))


def _minimum_residue(n: int, m: int, a: int, b: int) -> int:
    """Minimum of a*i+b mod m on 0<=i<n by Euclidean descent.

    Reverse the interval when the slope is in the upper half. Crossings
    of multiples of m reduce to a new residue interval modulo a<=m/2.
    No population, occurrence rank, or phase list is constructed.
    """
    best = m
    while True:
        a, b = a % m, b % m
        if a > m // 2:
            b, a = (b + a * (n - 1)) % m, m - a
        best = min(best, b)
        if not a or not best:
            return best
        crossings = (a * (n - 1) + b) // m
        if not crossings:
            return best
        n, m, a, b = crossings, a, -m, b - m


def _single_first(a: CarryBit, lower: int) -> int:
    # Invert the observed low half and minimize the resulting q-coordinate.
    inv = pow(a.b, -1, a.m)
    return lower + _minimum_residue(a.m // 2, a.m, inv, -inv * a.a - lower)


def first_positive_zero(
    actions: tuple[CarryBit, ...],
    *,
    max_states: int,
    reserve_bits: Callable[[int], None],
) -> int | None:
    """Least positive q satisfying every carry guard, or proof of no hit.

    F(A,+)=min(2 F(A_0,+),2 F(A_1,0)+1), and F(A,0) also
    allows zero. Each restriction halves the nonconstant ring. The memo
    contains normalized observable constraints and a positivity demand,
    never an elapsed index, witness history, rank or remaining fuel.
    """
    scratch = _Scratch(actions, max_states, reserve_bits)
    root = (_conjunction(actions), True)
    Key = tuple[tuple[CarryBit, ...] | None, bool]
    Edge = tuple[int, int, Key]
    memo: dict[Key, int | None] = {}
    stack: list[tuple[Key, tuple[Edge, ...] | None]] = [(root, None)]
    while stack:
        key, edges = stack.pop()
        if key in memo:
            continue
        acts, positive = key
        if edges is not None:
            candidates = [
                scale * val + r
                for scale, r, child in edges
                if (val := memo[child]) is not None
            ]
            memo[key] = min(candidates) if candidates else None
            continue
        scratch.admit()
        if acts is None:
            memo[key] = None
            continue
        # Evaluate the least permitted index only: this is a terminal
        # inequality witness, not a chronological search loop.
        least = int(positive)
        if all(a.at(least) == 0 for a in acts):
            memo[key] = least
            continue
        # The smallest two-bit alphabet has at most two allowed congruences.
        # Invert the half interval algebraically and consume the whole low
        # radix in one derivative, rather than opening redundant bit nodes.
        m = acts[0].m
        if m <= 4:
            first = acts[0]
            inv = pow(first.b, -1, m)
            residues = tuple(
                r
                for r in ((-inv * first.a) % m, ((1 - first.a) * inv) % m)
                if all(a.at(r) == 0 for a in acts if a.m <= m)
            )
            if acts[-1].m <= m:
                candidates = [m if positive and r == 0 else r for r in residues]
                memo[key] = min(candidates) if candidates else None
                continue
            edges = tuple(
                (
                    m,
                    r,
                    (
                        _conjunction(
                            tuple(
                                CarryBit.affine(a.m, a.a + a.b * r, m * a.b)
                                for a in acts
                                if a.m > m
                            )
                        ),
                        positive and r == 0,
                    ),
                )
                for r in residues
            )
        else:
            # Individual interval minima bound the common hit without
            # querying chronological phases. If the strongest bound is
            # feasible it is already the exact first witness.
            lower = max(_single_first(a, least) if a.at(least) else least for a in acts)
            if all(a.at(lower) == 0 for a in acts):
                memo[key] = lower
                continue
            edges = tuple(
                (
                    2,
                    r,
                    (
                        _conjunction(tuple(a.section(r) for a in acts)),
                        positive and r == 0,
                    ),
                )
                for r in (0, 1)
            )
        stack.append((key, edges))
        stack.extend((child, None) for _, _, child in edges if child not in memo)
    return memo[root]


def _floor_sum(n: int, m: int, a: int, b: int) -> int:
    qa, a = divmod(a, m)
    qb, b = divmod(b, m)
    out = qa * n * (n - 1) // 2 + qb * n
    while True:
        q, a = divmod(a, m)
        out += q * n * (n - 1) // 2
        q, b = divmod(b, m)
        out += q * n
        y = a * n + b
        if y < m:
            return out
        n, b = divmod(y, m)
        m, a = a, m


def _ones(a: CarryBit, period: int) -> int:
    return a.a * period if a.m == 1 else period // 2


def _pair(a: CarryBit, b: CarryBit, period: int) -> int:
    if a.m < b.m:
        a, b = b, a
    if b.m == 1:
        return b.a * _ones(a, period)
    m, n = a.m, b.m
    g = b.b * pow(a.b, -1, m) % n
    h = (b.a - g * a.a + g * (m // 2)) % n
    return (_floor_sum(m // 2, n, g, h + n // 2) - _floor_sum(m // 2, n, g, h)) * (
        period // m
    )


def _signed_gram(actions: tuple[CarryBit, ...], levels: int) -> int:
    # Cancel equal factors before terminal arithmetic; this is a signed
    # character, not a conjunction. A complete response period is required.
    parity: set[CarryBit] = set()
    for a in actions:
        parity.symmetric_difference_update((a,))
    period = max((a.m for a in parity), default=1)
    copies = levels - (period.bit_length() - 1)
    if copies < 0:
        raise ValueError("incomplete Cartier response period")
    if copies >= 3:
        return 0
    return (
        (
            period
            - 2 * sum(_ones(a, period) for a in parity)
            + 4 * sum(_pair(a, b, period) for a, b in combinations(sorted(parity), 2))
        )
        << copies
    ) % 8


_ODD_PREFIX = (1, 1, 1, 3, 3, 7, 7, 1)
Weight = tuple[int, int, int, int, int]


def _digit(state: Weight, i: int, t: int, j: int, sigma: int) -> Weight | None:
    borrow, v, prev_t, prev_u, unit = state
    d = t - ((j >> i) & 1) - borrow
    u, borrow = d & 1, int(d < 0)
    v += borrow
    if v >= 3:
        return None
    if i == 0:
        return borrow, v, t, u, (-unit if sigma == -1 and u else unit) % 8
    if i == 1:
        return borrow, v, prev_t | (t << 1), prev_u | (u << 1), unit
    wt, wu = prev_t | (t << 2), prev_u | (u << 2)
    unit = (
        unit * _ODD_PREFIX[wt] * _ODD_PREFIX[(j >> (i - 2)) & 7] * _ODD_PREFIX[wu] % 8
    )
    return borrow, v, wt >> 1, wu >> 1, unit


def _finish(state: Weight, i: int, j: int, sigma: int) -> int:
    for k in range(i, max(i, j.bit_length()) + 2):
        child = _digit(state, k, 0, j, sigma)
        if child is None:
            return 0
        state = child
    borrow, v, _, _, unit = state
    return 0 if borrow else (unit << v) % 8


@dataclass(frozen=True, slots=True)
class CarryHermiteCoefficient:
    selected: int
    hermite: int
    quotient_states: int
    terminal_contractions: int


def hermite_coefficient(
    actions: tuple[CarryBit, ...],
    start: int,
    stride_log: int,
    levels: int,
    order: int,
    sigma: int,
    *,
    max_states: int,
    reserve_bits: Callable[[int], None],
) -> CarryHermiteCoefficient:
    """One selected subset and one full weighted coefficient (mod 8).

    Absolute exponent t=start+2**stride_log*q. A complete observable period
    is required. The nonstationary case requires a canonical low prefix.
    No lower derivative array, physical row or period is constructed.
    """
    if levels < max((a.m.bit_length() - 1 for a in actions), default=0):
        raise ValueError("incomplete Cartier response period")
    # The receiving source has already bounded the section extent. If
    # the requested derivative is above its last exponent, it is zero;
    # do not run a long subtraction transducer to rediscover that fact.
    if order > start + (((1 << levels) - 1) << stride_log if levels else 0):
        return CarryHermiteCoefficient(0, 0, 0, 0)
    scratch = _Scratch(
        actions, max_states, reserve_bits, order.bit_length() + start.bit_length()
    )
    stop = order.bit_length() + 2 if order else 1
    stationary = stride_log >= stop
    if not stationary and start.bit_length() > stride_log:
        raise ValueError("nonstationary Hermite needs a canonical exponent prefix")
    initial: Weight | None = (0, 0, 0, 0, 1)
    read = min(stride_log, stop) if stationary else stride_log
    for i in range(read):
        assert initial is not None
        initial = _digit(initial, i, (start >> i) & 1, order, sigma)
        if initial is None:
            return CarryHermiteCoefficient(0, 0, 0, 0)
    assert initial is not None
    if stationary:
        weight = _finish(initial, read, order, sigma)
        gram = _signed_gram(actions, levels)
        return CarryHermiteCoefficient(
            gram if weight & 1 else 0, weight * gram % 8, 0, 1
        )
    Key = tuple[int, tuple[CarryBit, ...], Weight]
    root = (stride_log, actions, initial)
    memo: dict[Key, tuple[int, int]] = {}
    stack: list[tuple[Key, bool]] = [(root, False)]
    terminals = 0
    while stack:
        key, expanded = stack.pop()
        if key in memo:
            continue
        i, acts, state = key
        rem = levels - (i - stride_log)
        if not expanded:
            scratch.admit()
            if i >= stop or rem == 0:
                w = _finish(state, i, order, sigma)
                gram = _signed_gram(acts, rem)
                memo[key] = (gram if w & 1 else 0, w * gram % 8)
                terminals += 1
                continue
        children: list[Key] = []
        for r in (0, 1):
            ws = _digit(state, i, r, order, sigma)
            if ws is not None:
                children.append((i + 1, tuple(a.section(r) for a in acts), ws))
        if expanded:
            memo[key] = (
                sum(memo[c][0] for c in children) % 8,
                sum(memo[c][1] for c in children) % 8,
            )
        else:
            stack.append((key, True))
            stack.extend((c, False) for c in children if c not in memo)
    selected, hermite = memo[root]
    return CarryHermiteCoefficient(selected, hermite, scratch.states, terminals)
