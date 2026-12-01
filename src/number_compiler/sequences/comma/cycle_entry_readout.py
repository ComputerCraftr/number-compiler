"""Decimal words at a proof-bound repeated source-cycle Entry."""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from itertools import islice
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.sequences.comma.boundary_quotient import AffineWeight
from number_compiler.sequences.comma.entry_decimal import Charge, _floor_decimal

if TYPE_CHECKING:
    from number_compiler.sequences.comma.source_cycle_store import (
        SourceCycleLease,
        _IndexedSourceCycle,
    )
    from number_compiler.sequences.comma.source_descriptor_candidate import Position
    from number_compiler.sequences.comma.source_sector_candidate import EntrySector

_CYCLE_ENTRY_ISSUER = object()


class _CycleEntryAuthority:
    __slots__ = ("lease", "coordinates")

    def __init__(self, issuer: object, lease: SourceCycleLease) -> None:
        if issuer is not _CYCLE_ENTRY_ISSUER:
            raise PermissionError("compressed Entry must be issued by its source")
        self.lease = lease
        self.coordinates: tuple[object, ...] | None = None


@dataclass(frozen=True, slots=True)
class ScaledEntryOffset:
    """The query offset a*10**s+b, with bounded coefficient and signed collar."""

    coefficient: int
    exponent: int
    collar: int

    def __post_init__(self) -> None:
        require_integer(self.coefficient, "offset coefficient", 0)
        require_integer(self.exponent, "offset exponent", 0)
        require_integer(self.collar, "offset collar")
        if (
            self.exponent.bit_length() > 4096
            or self.coefficient.bit_length() > 128
            or abs(self.collar).bit_length() > 128
        ):
            raise ValueError("compressed offset exceeds its operand budget")
        if not self.coefficient and self.collar < 0:
            raise ValueError("Entry offset cannot be negative")
        if self.coefficient and self.exponent < abs(self.collar).bit_length():
            if self.coefficient * 10**self.exponent + self.collar < 0:
                raise ValueError("Entry offset cannot be negative")


def _at_most_scale(
    coefficient: int, exponent: int, collar: int, ceiling: int, charge_bits: Charge
) -> bool:
    """Compare a*10**s+b <= 10**ceiling without expanding a distant scale."""
    if not coefficient:
        return collar <= 0 or _floor_decimal(collar - 1, ceiling, charge_bits) == 0
    if exponent < abs(collar).bit_length():
        charge_bits(4 * exponent + coefficient.bit_length() + abs(collar).bit_length())
        value = coefficient * 10**exponent + collar
        if value <= 0:
            return True
        return _floor_decimal(value - 1, ceiling, charge_bits) == 0
    if exponent > ceiling:
        return False
    distance = ceiling - exponent
    if distance > coefficient.bit_length():
        return True
    charge_bits(4 * distance + coefficient.bit_length())
    difference = 10**distance - coefficient
    if difference > 0:
        return True
    if difference < 0:
        return False
    return collar <= 0


@dataclass(frozen=True, slots=True)
class CycleEntryCut:
    """A source-bound Entry cut with an index relative to its checked clock."""

    lease: SourceCycleLease
    cycles: int
    offset: ScaledEntryOffset
    base_clock: AffineWeight | None
    cycle_scale: Fraction | None
    cycle_constant: Fraction | None
    sector: EntrySector
    exponent: int
    multiplier: int
    beta: int
    _issuer: _CycleEntryAuthority = field(repr=False, compare=False)
    _seal: tuple[object, ...] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        if (
            type(self._issuer) is not _CycleEntryAuthority
            or self._issuer.lease is not self.lease
        ):
            raise PermissionError("compressed Entry must be issued by its source")
        coordinates = self._coordinates()
        if self._issuer.coordinates is None:
            self._issuer.coordinates = coordinates
        elif self._issuer.coordinates != coordinates:
            raise PermissionError(
                "compressed Entry authority has different coordinates"
            )
        object.__setattr__(self, "_seal", coordinates)

    def _coordinates(self) -> tuple[object, ...]:
        sector = self.sector
        clock = self.base_clock
        return (
            self.cycles,
            self.offset.coefficient,
            self.offset.exponent,
            self.offset.collar,
            None if clock is None else clock.numerator_scale,
            None if clock is None else clock.numerator_offset,
            None if clock is None else clock.denominator,
            self.cycle_scale,
            self.cycle_constant,
            sector.leading,
            sector.delta,
            sector.offset,
            sector.phase,
            sector.headroom,
            sector.period,
            sector.cycle_length,
            sector.germ_duration,
            sector.entry_displacement,
            sector.germ_displacement,
            self.exponent,
            self.multiplier,
            self.beta,
        )

    @property
    def operand_bits(self) -> int:
        values = (
            self.cycles,
            self.offset.coefficient,
            self.offset.exponent,
            self.offset.collar,
            self.exponent,
            self.multiplier,
            self.beta,
        )
        clock_values = (self.cycle_scale, self.cycle_constant)
        base_values = (
            ()
            if self.base_clock is None
            else (
                self.base_clock.numerator_scale,
                self.base_clock.numerator_offset,
                self.base_clock.denominator,
            )
        )
        return (
            sum(abs(value).bit_length() for value in values)
            + sum(
                abs(part).bit_length()
                for fraction in clock_values
                if fraction is not None
                for part in (fraction.numerator, fraction.denominator)
            )
            + sum(abs(value).bit_length() for value in base_values)
            + 256
        )

    def require_active(self) -> None:
        self.lease.require_active()
        if (
            type(self._issuer) is not _CycleEntryAuthority
            or self._issuer.lease is not self.lease
            or self._issuer.coordinates != self._seal
            or self._seal != self._coordinates()
        ):
            raise PermissionError("compressed Entry cut lost its source binding")

    def packed_value(
        self, start: int, count: int, *, charge_work: Charge, charge_bits: Charge
    ) -> tuple[int, int]:
        """Read an aligned decimal word without expanding index, offset, or endpoint."""
        self.require_active()
        require_integer(start, "decimal cut", 0)
        require_integer(count, "decimal word width", 1, 16)
        if not callable(charge_work) or not callable(charge_bits):
            raise TypeError("Entry word requires resource chargers")
        charge_work(1)
        charge_bits(
            start.bit_length()
            + count.bit_length()
            + self.offset.coefficient.bit_length()
            + self.offset.exponent.bit_length()
            + abs(self.offset.collar).bit_length()
            + self.multiplier.bit_length()
            + abs(self.beta).bit_length()
        )
        if start > self.exponent:
            return 0, count
        low_count = min(count, self.exponent - start)
        radix = 10**low_count
        a = self.multiplier * self.offset.coefficient
        b = self.multiplier * self.offset.collar + self.beta
        shift = self.offset.exponent
        if start < shift:
            low = _floor_decimal(b, start, charge_bits)
            distance = shift - start
            if distance < low_count:
                low += a * 10**distance
        else:
            carry = _floor_decimal(b, shift, charge_bits)
            low = _floor_decimal(a + carry, start - shift, charge_bits)
        value = low % radix
        if low_count < count:
            value += self.sector.leading * radix
        self.require_active()
        return value, count

    def word(
        self, start: int, count: int, *, charge_work: Charge, charge_bits: Charge
    ) -> tuple[int, ...]:
        value, width = self.packed_value(
            start, count, charge_work=charge_work, charge_bits=charge_bits
        )
        return digits_lsd(value, 10, width)

    def clock_receipt(
        self, *, charge_work: Charge, charge_bits: Charge
    ) -> (
        tuple[AffineWeight, int, EntrySector]
        | tuple[AffineWeight, int, EntrySector, Fraction, Fraction]
    ):
        """Demand the exact absolute source clock under this same lease."""
        from number_compiler.sequences.comma.source_clock_cache import (
            issued_source_clock,
        )

        self.require_active()
        store = self.lease._store
        with store._lock:
            source = store._require(self.lease)
            clock = issued_source_clock(
                source,
                repeat_action=self.cycles != 0,
                charge_work=charge_work,
                charge_bits=charge_bits,
            )
            self.require_active()
            return clock


def _admit_cycle_entry(
    lease: SourceCycleLease,
    cycles: int,
    offset: ScaledEntryOffset,
    base_clock: AffineWeight | None,
    sector: EntrySector,
    cycle_scale: Fraction | None,
    cycle_constant: Fraction | None,
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> CycleEntryCut | None:
    """Issue a later Entry only under its exact physical width and phase guard."""
    cycles = require_integer(cycles, "source-cycle count", 0)
    if cycles.bit_length() > 4096:
        raise ValueError("source-cycle count exceeds its operand budget")
    if type(offset) is not ScaledEntryOffset:
        raise TypeError("compressed Entry requires a scaled offset")
    lease.require_active()
    offset.__post_init__()
    exponent = 929 + 924 * cycles
    length = sector.cycle_length
    multiplier, remainder = divmod(sector.period, length)
    if remainder or sector.phase != exponent % 924 or sector.delta != 0:
        raise ValueError("compressed Entry sector has a different phase")
    charge_work(2 + offset.exponent.bit_length())
    charge_bits(
        cycles.bit_length()
        + offset.exponent.bit_length()
        + offset.coefficient.bit_length()
        + abs(offset.collar).bit_length()
        + exponent.bit_length()
    )
    phase = (
        offset.coefficient * pow(10, offset.exponent, length) + offset.collar
    ) % length
    edge = multiplier * (-phase % length) + sector.offset + sector.headroom
    coefficient = multiplier * offset.coefficient
    collar = multiplier * offset.collar + edge
    if not _at_most_scale(coefficient, offset.exponent, collar, exponent, charge_bits):
        return None
    beta = sector.offset + sector.entry_displacement[phase] - multiplier * phase
    result = CycleEntryCut(
        lease,
        cycles,
        offset,
        base_clock,
        cycle_scale,
        cycle_constant,
        sector,
        exponent,
        multiplier,
        beta,
        _CycleEntryAuthority(_CYCLE_ENTRY_ISSUER, lease),
    )
    result.require_active()
    return result


def source_cycle_entry_cut(
    lease: SourceCycleLease,
    cycles: int,
    offset: ScaledEntryOffset,
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> CycleEntryCut | None:
    """Check the source's complete ordered return before issuing a compact cut."""
    from number_compiler.sequences.comma.source_clock_cache import (
        issued_source_clock,
    )

    cycles = require_integer(cycles, "source-cycle count", 0)
    if cycles.bit_length() > 4096:
        raise ValueError("source-cycle count exceeds its operand budget")
    if type(offset) is not ScaledEntryOffset:
        raise TypeError("compressed Entry requires a scaled offset")
    offset.__post_init__()
    store = lease._store
    with store._lock:
        source = store._require(lease)
        charge_work(1)
        charge_bits(
            cycles.bit_length()
            + offset.coefficient.bit_length()
            + offset.exponent.bit_length()
            + abs(offset.collar).bit_length()
        )
        if not _at_most_scale(
            offset.coefficient,
            offset.exponent,
            offset.collar + 1,
            929 + 924 * cycles,
            charge_bits,
        ):
            return None
        if _checked_scoped_entry_release(source, charge_work, charge_bits):
            sector = _scoped_entry_sector(source, charge_work)
            origin, scale, constant = None, None, None
        else:
            clock = issued_source_clock(
                source,
                charge_work=charge_work,
                charge_bits=charge_bits,
                repeat_action=cycles != 0,
            )
            if len(clock) == 3 and cycles == 0:
                origin, _exponent, sector = clock
                scale, constant = None, None
            elif len(clock) == 5 and cycles != 0:
                origin, _exponent, sector, scale, constant = clock
            else:
                raise ValueError("source-clock returned no authenticated Entry action")
        result = _admit_cycle_entry(
            lease,
            cycles,
            offset,
            origin,
            sector,
            scale,
            constant,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        store._require(lease)
        return result


def _checked_scoped_entry_release(
    source: _IndexedSourceCycle, charge_work: Charge, charge_bits: Charge
) -> bool:
    """Require the separate scoped theorem receipt under this source lease."""
    from number_compiler.sequences.comma.source_entry_receipt import (
        issued_source_entry_receipt,
    )

    return issued_source_entry_receipt(
        source, charge_work=charge_work, charge_bits=charge_bits
    )


def _scoped_entry_sector(
    source: _IndexedSourceCycle, charge_work: Charge
) -> EntrySector:
    """Authenticate the cyclic source and the four Entry-crossing actions."""
    from number_compiler.sequences.comma.source_descriptor_candidate import (
        validated_descriptor_sectors,
    )
    from number_compiler.sequences.comma.source_sector_candidate import EntrySector

    cycle = source._load_cycle(charge_work)
    row = cycle.rows[-1]
    if (row.kind, row.digit, row.phase, row.crossings) != ("Z", 8, 1, 9):
        raise PermissionError("checked source-cycle wrap has a different entry row")
    charge_work(len(cycle.rows))
    exponent = 10 + sum(item.crossings for item in cycle.rows[:-1])
    if exponent != 925:
        raise PermissionError("checked source-cycle wrap has a different exponent")
    position: Position = ("Entry", 8, 0, 0)
    for number, (steps, programs) in enumerate(
        islice(source._rounds_for(row, position, charge_work), 5)
    ):
        if not steps or steps[0].source != position:
            raise PermissionError("source-cycle Entry path lost its successor")
        sectors = tuple(
            validated_descriptor_sectors(steps, programs, exponent, charge_work)
        )
        if number == 4:
            if (exponent, position) != (929, ("Entry", 1, 0, 3)):
                raise PermissionError("source-cycle Entry target changed")
            sector = sectors[0][1]
            if type(sector) is not EntrySector:
                raise PermissionError("source-cycle Entry target has no sector")
            return sector
        successor = steps[-1].successor
        if (
            steps[-1].action != "Cross"
            or successor is None
            or successor[:3] != ("Entry", 1, 1)
        ):
            raise PermissionError("source-cycle Entry has a different crossing")
        position = ("Entry", 1, 0, successor[3])
        exponent += 1
    raise PermissionError("source-cycle Entry action is incomplete")
