"""Shared affine clock coordinates and authenticated CRT index readouts."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from types import ModuleType
from typing import TYPE_CHECKING, Protocol, cast

from number_compiler.arithmetic.contracts.input_validation import is_object_tuple
from number_compiler.sequences.comma.arithmetic import decimal_sector
from number_compiler.sequences.comma.entry_decimal import floor_decimal_scale
from number_compiler.sequences.comma.rational_entry_readout import admit_rational_entry
from number_compiler.sequences.comma.source_clock_locator import (
    clock_sector_preflight,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    DescriptorStep,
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
    def prepare_clock_workspace(self, nodes: int) -> None: ...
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

    def prepare_clock_workspace(self, nodes: int) -> None:
        """Literal comparisons have no ledger-owned carry memo to retire."""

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
    clock: CRTWeightedClock,
    source: IndexedSourceCycle,
    query: IndexQuery,
    work: Charge,
    bits: Charge,
) -> LocatedEntry | SignedSourceCut:
    """Select a guarded sector from the single admitted CRT owner."""
    from number_compiler.sequences.comma.crt_selection import locate_crt_source
    from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock

    if type(clock) is not CRTWeightedClock:
        raise PermissionError("weighted clock has a foreign receipt type")
    return locate_crt_source(clock, source, query, work, bits)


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
