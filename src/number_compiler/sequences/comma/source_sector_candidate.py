"""Untrusted interpreter for the native grouped source-sector formulas.

The finite tables supplied here are candidates, not kernel evidence. A release
must independently bind their exact bytes and the interpreter correspondence.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING, TypeAlias

from number_compiler.sequences.comma.arithmetic import phase_prefix_displacement

if TYPE_CHECKING:
    from number_compiler.sequences.comma.entry_decimal import EntryOffsetCut
    from number_compiler.sequences.comma.rational_entry_readout import RationalEntryCut

Charge = Callable[[int], None]


def _nat(value: int, name: str) -> None:
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a natural number")


def _minus(left: int, right: int) -> int:
    return max(0, left - right)


@dataclass(frozen=True, slots=True)
class PhysicalFragment:
    """A fixed-sector physical prefix with exact source and edge count."""

    source: int
    leading: int
    steps: int
    strict_increment: int | None = None

    def at(
        self,
        offset: int,
        *,
        charge_work: Charge | None = None,
        charge_bits: Charge | None = None,
    ) -> int:
        if type(offset) is not int or not 0 <= offset <= self.steps:
            raise ValueError("offset is outside the physical fragment")
        if charge_work is not None:
            charge_work(1)
        if charge_bits is not None:
            charge_bits(self.source.bit_length() + offset.bit_length() + 16)
        if self.strict_increment is not None:
            return self.source + offset * self.strict_increment
        return self.source + phase_prefix_displacement(
            self.leading, self.source % 10, offset
        )


@dataclass(frozen=True, slots=True)
class EntrySector:
    """One Entry source with its proposed finite primitive results."""

    leading: int
    delta: int
    offset: int
    phase: int
    headroom: int
    period: int
    cycle_length: int
    germ_duration: int
    entry_displacement: tuple[int, ...]
    germ_displacement: tuple[int, ...]

    def __post_init__(self) -> None:
        for name in (
            "leading",
            "delta",
            "offset",
            "phase",
            "headroom",
            "period",
            "cycle_length",
            "germ_duration",
        ):
            _nat(getattr(self, name), name)
        if (
            not 1 <= self.leading <= 9
            or self.offset > 98
            or self.phase >= 924
            or not self.period
            or not self.cycle_length
        ):
            raise ValueError("invalid Entry source or zero cycle primitive")
        _table(self.entry_displacement, self.cycle_length, "entry displacement")
        _table(self.germ_displacement, self.germ_duration + 1, "germ displacement")


@dataclass(frozen=True, slots=True)
class NearSector:
    """One Near source with its proposed closed germ displacement table."""

    leading: int
    delta: int
    headroom: int
    germ_duration: int
    germ_displacement: tuple[int, ...]

    def __post_init__(self) -> None:
        for name in ("leading", "delta", "headroom", "germ_duration"):
            _nat(getattr(self, name), name)
        if not 1 <= self.leading <= 9 or not 1 <= self.headroom <= 540:
            raise ValueError("invalid Near source")
        _table(self.germ_displacement, self.germ_duration + 1, "germ displacement")


def _table(values: tuple[int, ...], expected: int, name: str) -> None:
    if type(values) is not tuple or len(values) != expected:
        raise ValueError(f"{name} has the wrong exact length")
    for value in values:
        _nat(value, name)
    if not values or values[0] != 0:
        raise ValueError(f"{name} must start at zero")


Sector: TypeAlias = EntrySector | NearSector
DecimalSourceCut: TypeAlias = "SignedSourceCut | EntryOffsetCut | RationalEntryCut"


@dataclass(frozen=True, slots=True)
class SignedSourceCut:
    """Exact decimal expression selected by the finite writer equations."""

    coefficient: int
    exponent: int
    correction: int

    def value(self) -> int:
        scale: int = 10**self.exponent
        return max(0, self.coefficient * scale + self.correction)


def sector_duration_and_cut(
    sector: Sector, exponent: int, cut: int, *, charge_work: Charge, charge_bits: Charge
) -> tuple[int, int]:
    """Evaluate one bounded literal cut using natural-number subtraction."""
    duration, result = sector_decimal_cut(
        sector, exponent, cut, charge_work=charge_work, charge_bits=charge_bits
    )
    return duration, result.value()


def sector_decimal_cut(
    sector: Sector,
    exponent: int,
    cut: int,
    *,
    charge_work: Charge,
    charge_bits: Charge,
    spatial: bool = False,
) -> tuple[int, DecimalSourceCut]:
    """Use the same selected sector equations to issue a decimal expression."""
    if type(sector) not in (EntrySector, NearSector):
        raise TypeError("source sector must have an exact supported type")
    _nat(exponent, "exponent")
    _nat(cut, "cut")
    if exponent < 5 or not callable(charge_work) or not callable(charge_bits):
        raise ValueError("sector needs exponent at least five and resource chargers")
    if isinstance(sector, EntrySector) and exponent % 924 != sector.phase:
        raise ValueError("Entry primitive phase does not match the exponent")
    charge_work(1)
    physical_exponent = exponent + sector.delta
    charge_bits(4 * physical_exponent + 1)
    entry = 0
    if isinstance(sector, EntrySector):
        scale = 10**physical_exponent
        entry = (
            _minus(_minus(scale, sector.offset), sector.headroom) // sector.period
        ) * sector.cycle_length
    duration = entry + sector.germ_duration
    if cut > duration:
        raise ValueError("cut exceeds sector duration")
    if isinstance(sector, EntrySector) and cut <= entry:
        if spatial:
            from number_compiler.sequences.comma.entry_decimal import entry_offset_cut

            issued = entry_offset_cut(
                sector, exponent, cut, charge_work=charge_work, charge_bits=charge_bits
            )
            if issued is not None:
                return duration, issued
        quotient, remainder = divmod(cut, sector.cycle_length)
        return duration, SignedSourceCut(
            sector.leading,
            physical_exponent,
            sector.offset
            + quotient * sector.period
            + sector.entry_displacement[remainder],
        )
    displacement = sector.germ_displacement[cut - entry]
    return duration, SignedSourceCut(
        sector.leading + 1, physical_exponent, -_minus(sector.headroom, displacement)
    )
