"""Inverse weighted source clock, with no traversal of completed phase wraps.

Only the live indexed v4 lease may supply the round recipes.  The affine
weights are derived from those authenticated recipes, not from a new release
registry or a table of physical occurrence counts.  A finite tree represents
one ordered cycle; its power is the geometric elapsed-time equation.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from os import environ
from types import ModuleType
from typing import TYPE_CHECKING, Protocol, cast

from number_compiler.arithmetic.contracts.input_validation import is_object_tuple
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.sequences.comma.arithmetic import decimal_sector
from number_compiler.sequences.comma.entry_decimal import floor_decimal_scale
from number_compiler.sequences.comma.rational_entry_readout import admit_rational_entry
from number_compiler.sequences.comma.source_clock_locator import (
    check_fork,
    clock_sector,
    clock_sector_preflight,
    fold_round_clock,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    DescriptorStep,
    Position,
    SectorKey,
    validated_descriptor_sectors,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    EntrySector,
    Sector,
    SignedSourceCut,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
    from number_compiler.sequences.comma.rational_entry_readout import RationalEntryCut

Charge = Callable[[int], None]
ORIGIN_INDEX = 412987860  # admitted v4 first northern child, one-based
ORIGIN_EXPONENT = 10
PERIOD = 924
# The certified cycle origin obeys I(h) < 10 ** (ORIGIN_EXPONENT + PERIOD*h).
# Past this bound at least one complete 314-fork revolution would be replayed
# by the ordinary visitor. Retain this landmark for cross-wrap verification.
DEEP_DEFAULT_INDEX = 10 ** (ORIGIN_EXPONENT + PERIOD)
# The checked CRT source is valid at ORIGIN_INDEX. This smaller first-revolution
# threshold is only a cost gate; short queries still prefer the smaller reader.
CRT_DEFAULT_INDEX = 10**256


def clock_words(*values: int) -> int:
    return sum(max(1, (abs(v).bit_length() + 63) // 64) for v in values)


@dataclass(frozen=True, slots=True)
class RationalOrigin:
    """An integral, one-based source index (a*10**exponent+c)/d."""

    a: int
    exponent: int
    c: int
    d: int

    def numerator_quotient_mod(self, start: int, modulus: int, bits: Charge) -> int:
        if start <= self.exponent:
            return (
                self.a * pow(10, self.exponent - start, modulus)
                + floor_decimal_scale(self.c, start, bits)
            ) % modulus
        return (
            floor_decimal_scale(
                self.a + floor_decimal_scale(self.c, self.exponent, bits),
                start - self.exponent,
                bits,
            )
            % modulus
        )

    def band(self, start: int, count: int, bits: Charge) -> int:
        return self.numerator_quotient_mod(start, self.d * 10**count, bits) // self.d

    def residue(self, modulus: int) -> int:
        return (
            (self.a * pow(10, self.exponent, self.d * modulus) + self.c)
            % (self.d * modulus)
        ) // self.d

    def at_exponent(self, exponent: int) -> RationalOrigin:
        # Only the finite within-cycle exponent difference is converted.
        if exponent < self.exponent or exponent - self.exponent > PERIOD:
            raise ValueError("origin exponent is outside its selected cycle")
        power = 10 ** (exponent - self.exponent)
        return RationalOrigin(self.a, exponent, self.c * power, self.d * power)


class IndexQuery(Protocol):
    """Exact comparison/readout interface for a positive absolute index."""

    @property
    def length(self) -> int: ...
    def ge(self, origin: RationalOrigin) -> bool: ...
    def band(self, start: int, count: int) -> int: ...


class LiteralIndexQuery:
    """Literal input is already expanded; the endpoint and offset are not."""

    def __init__(self, index: int, work: Charge, bits: Charge) -> None:
        self.index = index
        self.work = work
        self.bits = bits
        self._length: int | None = None
        self._denominator = 0
        self._scaled = 0

    @property
    def length(self) -> int:
        if self._length is None:
            self.bits(3 * self.index.bit_length())
            self._length = decimal_sector(self.index).exponent + 1
        return self._length

    def ge(self, origin: RationalOrigin) -> bool:
        self.work(1)
        if self._denominator != origin.d:
            self.bits(self.index.bit_length() + origin.d.bit_length())
            self._scaled = self.index * origin.d
            self._denominator = origin.d
        return (
            floor_decimal_scale(self._scaled - origin.c, origin.exponent, self.bits)
            >= origin.a
        )

    def band(self, start: int, count: int) -> int:
        self.work(1)
        radix: int = 10**count
        return floor_decimal_scale(self.index, start, self.bits) % radix


@dataclass(frozen=True, slots=True)
class ClockAction:
    """Elapsed steps = scale*10**p+constant; next exponent = p+advance."""

    scale: Fraction
    constant: Fraction
    advance: int

    def then(self, other: ClockAction) -> ClockAction:
        return ClockAction(
            self.scale + other.scale * 10**self.advance,
            self.constant + other.constant,
            self.advance + other.advance,
        )

    @property
    def words(self) -> int:
        return 8 + clock_words(
            self.scale.numerator,
            self.scale.denominator,
            self.constant.numerator,
            self.constant.denominator,
            self.advance,
        )


@dataclass(frozen=True, slots=True)
class ClockNode:
    action: ClockAction
    key: SectorKey | None = None
    left: ClockNode | None = None
    right: ClockNode | None = None


@dataclass(frozen=True, slots=True)
class WeightedClock:
    root: ClockNode
    denominator: int
    geometric: Fraction
    lower_digits: int
    upper_digits: int
    rounds: int

    def origin(
        self, h: int, scale: Fraction = Fraction(0), constant: Fraction = Fraction(0)
    ) -> RationalOrigin:
        d = self.denominator
        a = (self.geometric + scale) * d
        c = (
            ORIGIN_INDEX
            - self.geometric * 10**ORIGIN_EXPONENT
            + self.root.action.constant * h
            + constant
        ) * d
        if a.denominator != 1 or c.denominator != 1:
            raise ArithmeticError("weighted source denominator did not close")
        return RationalOrigin(a.numerator, ORIGIN_EXPONENT + PERIOD * h, c.numerator, d)

    def locate_round(
        self, query: IndexQuery, report: Callable[[str, int], None]
    ) -> tuple[int, ClockNode, ClockAction]:
        # Bound h by the index length before evaluating any full-scale power.
        # For h>=1, 10**(lower+924*(h-1)) <= I(h) <=
        # 10**(upper+924*h), proved from the positive geometric clock below.
        n = query.length
        lo = max(0, (n - 1 - self.upper_digits) // PERIOD)
        hi = max(0, 1 + (n - 1 - self.lower_digits) // PERIOD)
        if hi < lo:
            raise ArithmeticError("source-cycle length bracket is empty")

        def reached(
            h: int, scale: Fraction = Fraction(0), constant: Fraction = Fraction(0)
        ) -> bool:
            report("comma_weighted_locator_comparisons", 1)
            return query.ge(self.origin(h, scale, constant))

        while lo < hi:
            middle = (lo + hi + 1) // 2
            if reached(middle):
                lo = middle
            else:
                hi = middle - 1
        h = lo
        if not reached(h) or reached(h + 1):
            raise ArithmeticError("weighted cycle inverse failed its exact interval")
        report("comma_weighted_locator_queries", 1)
        prefix = ClockAction(Fraction(0), Fraction(0), 0)
        node = self.root
        while node.key is None:
            left, right = node.left, node.right
            if left is None or right is None:
                raise ArithmeticError("weighted clock branch lost its ordered children")
            middle_action = prefix.then(left.action)
            report("comma_weighted_locator_tree_visits", 1)
            if reached(h, middle_action.scale, middle_action.constant):
                prefix, node = middle_action, right
            else:
                node = left
        if not reached(h, prefix.scale, prefix.constant):
            raise ArithmeticError("weighted round starts after its query")
        end = prefix.then(node.action)
        if reached(h, end.scale, end.constant):
            raise ArithmeticError("weighted round ends before its query")
        return h, node, prefix


def build_weighted_clock(
    source: IndexedSourceCycle,
    work: Charge,
    bits: Charge,
    retain: Callable[[int], None],
) -> WeightedClock:
    """Authenticate each distinct source-cycle round once; keep only actions.

    The caller supplies a transaction reservation and checks file revision and
    the release lease before publishing the resulting tree. No per-wrap nodes.
    """
    cycle = source.clock_cycle(work)
    leaves: list[ClockNode] = []
    exponent = ORIGIN_EXPONENT
    denominator = 1
    # The cycle origin is supplied by the registered source theorem. Each
    # following chart is checked against the ordered source export.
    for row in cycle.rows:
        if row.phase != exponent % PERIOD:
            raise PermissionError("weighted clock row has wrong receiving phase")
        pos: Position = (
            ("Near", row.digit - 1, 0, 1)
            if row.kind == "N"
            else ("Entry", row.digit, 0, 0)
        )
        for number in range(row.crossings + 1):
            key: SectorKey = (exponent % PERIOD, pos)
            with source.clock_recipe(key, work) as recipe:
                steps, programs = recipe
                crossing = number < row.crossings
                if (
                    not steps
                    or steps[0].source != pos
                    or steps[-1].action != ("Cross" if crossing else "Stop")
                ):
                    raise PermissionError(
                        "weighted clock recipe has wrong ordered source"
                    )
                scale, constant, terminal = fold_round_clock(
                    steps,
                    programs,
                    exponent,
                    charge_work=work,
                    charge_bits=bits,
                    check_cycle=True,
                )
                if crossing:
                    successor = steps[-1].successor
                    if successor is None or successor[:3] != ("Entry", 1, 1):
                        raise PermissionError(
                            "weighted clock crossing has wrong target"
                        )
                    pos = ("Entry", 1, 0, successor[3])
                else:
                    check_fork(terminal, exponent, row, work)
                    constant += 1  # exact selected fork edge
                action = ClockAction(scale, constant, int(crossing))
                if scale < 0 or scale * 10**exponent + constant <= 0:
                    raise PermissionError(
                        "weighted clock action must have positive duration"
                    )
                denominator = lcm(denominator, scale.denominator, constant.denominator)
                retain(action.words + 8)
                leaves.append(ClockNode(action, key))
                source.ledger.bump(keys.COMMA_WEIGHTED_CLOCK_ROUNDS)
                exponent += int(crossing)
    if exponent != ORIGIN_EXPONENT + PERIOD or not leaves:
        raise PermissionError(
            "weighted clock does not return through its certified period"
        )
    count = len(leaves)

    # A depth-first postorder keeps only one pending sibling at each level.
    # Reserve both the traversal frames and completed sibling references.
    with source.clock_workspace(nodes=8 * (count.bit_length() + 1)):
        pending = [(0, count, False)]
        completed: dict[tuple[int, int], ClockNode] = {}
        while pending:
            lo, hi, finish = pending.pop()
            if hi - lo == 1:
                completed[lo, hi] = leaves[lo]
                continue
            mid = (lo + hi) // 2
            if not finish:
                pending.extend(((lo, hi, True), (mid, hi, False), (lo, mid, False)))
                continue
            left = completed.pop((lo, mid))
            right = completed.pop((mid, hi))
            work(1)
            action = left.action.then(right.action)
            bits(64 * action.words)
            retain(action.words + 4)
            completed[lo, hi] = ClockNode(action, left=left, right=right)
        root = completed[0, count]
    if (
        root.action.advance != PERIOD
        or root.action.scale <= 0
        or root.action.constant < 0
    ):
        raise PermissionError("weighted cycle has an unsupported elapsed clock")
    geom = root.action.scale / (10**PERIOD - 1)
    denominator = lcm(denominator, geom.denominator)
    # A = first completed cycle's scaled part. For h>=1,
    # A*10**(924*(h-1)) <= I(h) and
    # I(h) <= (I0+A+beta)*10**(924*h) (h<=10**(924*h)).
    a = root.action.scale * 10**ORIGIN_EXPONENT
    upper = Fraction(ORIGIN_INDEX) + a + root.action.constant
    lower_digits = max(0, len(str(a.numerator)) - len(str(a.denominator)) - 1)
    upper_digits = max(0, len(str(upper.numerator)) - len(str(upper.denominator)) + 2)
    if a < 10**lower_digits or upper > 10**upper_digits:
        raise ArithmeticError("weighted cycle length bound failed")
    retain(16 + clock_words(denominator, geom.numerator, geom.denominator))
    return WeightedClock(root, denominator, geom, lower_digits, upper_digits, count)


@dataclass(frozen=True, slots=True)
class LocatedEntry:
    sector: EntrySector
    exponent: int
    origin: RationalOrigin
    multiplier: int
    beta: int


WeightedArc = Callable[[int, int, int, int], object]
WeightedArcReceipt = tuple[
    int, int, int, int, int, int, int, int, int, int, int, int, int, int
]


def weighted_arc_callable(kernel: ModuleType | None) -> WeightedArc | None:
    """Resolve the optional four-integer native boundary without loading it."""
    if kernel is None:
        return None
    value: object = getattr(kernel, "weighted_arc", None)
    if value is None:
        return None
    if not callable(value):
        raise PermissionError("native weighted arc is not callable")
    # The extension ABI takes four integers; its output is checked separately.
    return cast(WeightedArc, value)


def checked_weighted_arc_receipt(value: object) -> WeightedArcReceipt:
    """Check the complete native tuple before exposing its typed fields."""
    if (
        not is_object_tuple(value)
        or len(value) != 14
        or any(type(field) is not int for field in value)
    ):
        raise PermissionError("native weighted arc returned a malformed receipt")
    # Every element and the exact tuple width have just been checked.
    return cast(WeightedArcReceipt, value)


def native_sector_clock(
    arc: WeightedArc,
    step: DescriptorStep,
    sector: Sector,
    exponent: int,
    work: Charge,
    bits: Charge,
) -> tuple[Fraction, Fraction]:
    """Consume a native arc only after the same source-sector admission."""
    preflight = clock_sector_preflight(sector, exponent, work, bits)
    if isinstance(sector, EntrySector):
        entry = True
        coordinate = sector.offset
    else:
        entry = False
        coordinate = sector.headroom
    residue = preflight[2] if preflight is not None else 0
    receipt = checked_weighted_arc_receipt(
        arc(sector.leading, coordinate, residue, int(entry))
    )
    (
        anchor,
        seam,
        length,
        displacement,
        _last,
        headroom,
        next_f,
        next_x,
        fork,
        advance,
        scale,
        constant,
        denominator,
        immediate,
    ) = receipt
    divisor = gcd(sector.leading, 10)
    expected_anchor = (coordinate if entry else -coordinate) % divisor
    if (
        anchor != expected_anchor
        or length != 10 // divisor
        or displacement <= 0
        or displacement % length
        or denominator != displacement // length
        or scale != int(entry)
        or immediate != int(not entry and coordinate <= int(sector.leading < 9))
        or (not immediate and not 0 <= seam < displacement)
        or (
            isinstance(sector, EntrySector)
            and (
                displacement != sector.period
                or length != sector.cycle_length
                or preflight is None
                or preflight[0] != denominator
            )
        )
        or headroom != sector.headroom - sector.germ_displacement[-1]
    ):
        raise PermissionError("native weighted arc lost its source geometry")
    if isinstance(sector, EntrySector):
        assert preflight is not None
        multiplier, edge, residue = preflight
        expected_constant = (
            (sector.germ_duration + 1) * multiplier
            - edge
            - (residue - edge) % sector.period
        )
    else:
        expected_constant = (sector.germ_duration + 1) * denominator
    if constant != expected_constant:
        raise PermissionError("native weighted arc changed its elapsed weight")
    if step.action == "Stop":
        if step.successor is not None or fork != sector.leading + 1 or advance != 0:
            raise PermissionError("native weighted arc changed its terminal fork")
    elif (
        fork != -1
        or advance != int(step.action == "Cross")
        or step.successor != ("Entry", next_f, advance, next_x)
    ):
        raise PermissionError("native weighted arc changed its ordered receiver")
    # Native receipts include the physical crossing/fork edge; the locator
    # composes that edge separately after the sector's strict-run duration.
    return Fraction(scale, denominator), Fraction(constant, denominator) - 1


def locate_source(
    clock: WeightedClock | CRTWeightedClock,
    source: IndexedSourceCycle,
    query: IndexQuery,
    work: Charge,
    bits: Charge,
) -> LocatedEntry | SignedSourceCut:
    """Select a guarded sector; the Entry result retains an absolute origin."""
    if not isinstance(clock, WeightedClock):
        from number_compiler.sequences.comma.crt_selection import locate_crt_source
        from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock

        if type(clock) is not CRTWeightedClock:
            raise PermissionError("weighted clock has a foreign receipt type")
        return locate_crt_source(clock, source, query, work, bits)
    source.require_active()
    native: WeightedArc | None = None
    if environ.get("NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC") == "1":
        from number_compiler.sequences.comma.native_tile_receiver import (
            native_decimal_kernel,
        )

        native = weighted_arc_callable(native_decimal_kernel())
    h, node, prefix = clock.locate_round(query, source.ledger.bump)
    if node.key is None:
        raise ArithmeticError("weighted clock has no selected source")
    exponent = ORIGIN_EXPONENT + PERIOD * h + prefix.advance
    # Only the selected round is decoded again. Its sector durations are
    # checked relative to the same rational prefix, including strict seams.
    base_delta = prefix.advance
    scale = prefix.scale
    constant = prefix.constant
    factor = 10**base_delta
    steps, programs = source.clock_round(node.key, work)
    for step, sector in validated_descriptor_sectors(steps, programs, exponent, work):
        if native is None:
            a, b = clock_sector(sector, exponent, work, bits)
        else:
            a, b = native_sector_clock(native, step, sector, exponent, work, bits)
            source.ledger.bump(keys.COMMA_WEIGHTED_NATIVE_ARCS)
        after_scale = scale + a * factor
        after_constant = constant + b + 1
        end = clock.origin(h, after_scale, after_constant)
        source.ledger.bump(keys.COMMA_WEIGHTED_LOCATOR_SECTOR_CHECKS)
        if query.ge(end):
            scale, constant = after_scale, after_constant
            continue
        origin = clock.origin(h, scale, constant)
        if not query.ge(origin):
            raise ArithmeticError("weighted sector begins after the query")
        physical = exponent + sector.delta
        if isinstance(sector, EntrySector):
            germ_scale = after_scale
            germ_constant = after_constant - sector.germ_duration - 1
            germ = clock.origin(h, germ_scale, germ_constant)
            # The complete-cycle prefix includes its exact endpoint.
            if not query.ge(clock.origin(h, germ_scale, germ_constant + 1)):
                multiplier, remainder = divmod(sector.period, sector.cycle_length)
                if remainder:
                    raise PermissionError("weighted Entry multiplier is not integral")
                phase = (query.band(0, 1) - origin.residue(10)) % sector.cycle_length
                beta = (
                    sector.offset
                    + sector.entry_displacement[phase]
                    - multiplier * phase
                )
                return LocatedEntry(sector, physical, origin, multiplier, beta)
            origin = germ
        # A finite germ cut is recovered from a bounded residue, not by
        # constructing n-I. The exact interval above authenticates the lift.
        count = len(str(sector.germ_duration + 1))
        radix: int = 10**count
        offset = (query.band(0, count) - origin.residue(radix)) % radix
        if not 0 <= offset <= sector.germ_duration:
            raise ArithmeticError("weighted finite germ offset escaped its guard")
        return SignedSourceCut(
            sector.leading + 1,
            physical,
            -max(0, sector.headroom - sector.germ_displacement[offset]),
        )
    raise ArithmeticError("weighted locator did not select a sector")


def literal_cut(
    located: LocatedEntry | SignedSourceCut, index: int, work: Charge, bits: Charge
) -> RationalEntryCut | SignedSourceCut:
    if isinstance(located, SignedSourceCut):
        return located
    origin = located.origin.at_exponent(located.exponent)
    result = admit_rational_entry(
        index,
        located.exponent,
        located.sector,
        origin.a,
        origin.c,
        origin.d,
        charge_work=work,
        charge_bits=bits,
    )
    if result is None or (result.multiplier, result.beta) != (
        located.multiplier,
        located.beta,
    ):
        raise PermissionError("weighted Entry cut does not refine its source guard")
    return result
