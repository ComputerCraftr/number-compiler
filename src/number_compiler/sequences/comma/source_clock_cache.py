"""Reuse checked source-cycle clock summaries under the existing process lease."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from fractions import Fraction
from typing import Final, Protocol

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    is_exact_object_tuple,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.resources.process_cache import (
    MISSING,
    ImmutableValue,
    ProcessCache,
)
from number_compiler.sequences.comma.boundary_quotient import AffineWeight
from number_compiler.sequences.comma.source_clock_locator import source_clock_at_entry
from number_compiler.sequences.comma.source_cycle_candidate import (
    SourceCycleCandidate,
    SourceCycleRow,
)
from number_compiler.sequences.comma.source_cycle_index import INDEX_SHA256
from number_compiler.sequences.comma.source_descriptor_candidate import (
    Position,
    Recipe,
    SectorKey,
)
from number_compiler.sequences.comma.source_sector_candidate import EntrySector

Clock = (
    tuple[AffineWeight, int, EntrySector]
    | tuple[AffineWeight, int, EntrySector, Fraction, Fraction]
)
Charge = Callable[[int], None]
_CLOCK_ISSUER = object()
_CLOCK_VERSION: Final[str] = "comma-source-entry-clock-v1"


class SourceClockOwner(Protocol):
    """Operations issued by the active indexed source-cycle owner."""

    artifact_sha256: str
    ledger: ResourceLedger

    @property
    def clock_cache(self) -> ProcessCache | None: ...

    def require_active(self) -> None: ...

    def export_revision(self) -> tuple[int, int, int, int, int] | None: ...

    def clock_prefix(
        self, index: int, charge_work: Charge, charge_bits: Charge
    ) -> int: ...

    def clock_round(self, key: SectorKey, charge_work: Charge) -> Recipe: ...

    def clock_cycle(self, charge_work: Charge) -> SourceCycleCandidate: ...

    def clock_rounds(
        self, row: SourceCycleRow, position: Position, charge_work: Charge
    ) -> Iterable[Recipe]: ...


def _encode(clock: Clock) -> tuple[ImmutableValue, ...]:
    weight, exponent, sector = clock[:3]
    fields: tuple[ImmutableValue, ...] = (
        weight.numerator_scale,
        weight.numerator_offset,
        weight.denominator,
        exponent,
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
    )
    if len(clock) == 5:
        scale, constant = clock[3:]
        fields += (
            scale.numerator,
            scale.denominator,
            constant.numerator,
            constant.denominator,
        )
    return fields


def _decode(record: object, repeat_action: bool) -> Clock:
    if not is_exact_object_tuple(record) or len(record) != (
        18 if repeat_action else 14
    ):
        raise PermissionError("shared Entry clock has invalid shape")
    fields = record[:12]
    if not is_exact_integer_tuple(fields):
        raise PermissionError("shared Entry clock has invalid fields")
    entry_displacement, germ_displacement = record[12:14]
    if not is_exact_integer_tuple(entry_displacement) or not is_exact_integer_tuple(
        germ_displacement
    ):
        raise PermissionError("shared Entry clock has invalid displacement")
    weight = AffineWeight(fields[0], fields[1], fields[2])
    if (weight.numerator_scale, weight.numerator_offset, weight.denominator) != record[
        :3
    ] or record[3] != 929:
        raise PermissionError("shared Entry clock has invalid origin")
    sector = EntrySector(
        fields[4],
        fields[5],
        fields[6],
        fields[7],
        fields[8],
        fields[9],
        fields[10],
        fields[11],
        entry_displacement,
        germ_displacement,
    )
    if (sector.leading, sector.delta, sector.offset, sector.phase) != (1, 0, 3, 5):
        raise PermissionError("shared Entry clock has a foreign sector")
    if not repeat_action:
        return weight, 929, sector
    cycle_fields = record[14:]
    if not is_exact_integer_tuple(cycle_fields):
        raise PermissionError("shared Entry cycle clock has invalid fields")
    if cycle_fields[1] <= 0 or cycle_fields[3] <= 0:
        raise PermissionError("shared Entry cycle clock has invalid denominator")
    scale = Fraction(cycle_fields[0], cycle_fields[1])
    constant = Fraction(cycle_fields[2], cycle_fields[3])
    if (
        scale.numerator,
        scale.denominator,
        constant.numerator,
        constant.denominator,
    ) != record[14:]:
        raise PermissionError("shared Entry cycle clock is not canonical")
    return weight, 929, sector, scale, constant


def _fold(
    source: SourceClockOwner,
    repeat_action: bool,
    charge_work: Charge,
    charge_bits: Charge,
) -> Clock:
    return source_clock_at_entry(
        prefix_cut=lambda cut: source.clock_prefix(cut, charge_work, charge_bits),
        prelude=lambda number, pos: source.clock_round((5 + number, pos), charge_work),
        cycle=lambda: source.clock_cycle(charge_work),
        rounds_for=lambda row, pos: source.clock_rounds(row, pos, charge_work),
        charge_work=charge_work,
        charge_bits=charge_bits,
        repeat_action=repeat_action,
    )


def issued_source_clock(
    source: SourceClockOwner,
    *,
    repeat_action: bool,
    charge_work: Charge,
    charge_bits: Charge,
) -> Clock:
    """Issue one summary or reuse a release- and file-revision-bound summary."""
    source.require_active()
    cache = source.clock_cache
    if cache is None or not cache.enabled:
        return _fold(source, repeat_action, charge_work, charge_bits)
    stamp = source.export_revision()
    if stamp is None:
        return _fold(source, repeat_action, charge_work, charge_bits)
    try:
        lease = cache.acquire(
            "comma-source-entry-clock",
            _CLOCK_VERSION,
            (source.artifact_sha256, INDEX_SHA256, *stamp),
        )
    except BlockContextBudgetExceeded:
        return _fold(source, repeat_action, charge_work, charge_bits)
    key = ("cycle" if repeat_action else "first",)
    with lease:
        charge_work(1)
        stored = lease.get_issued(key, _CLOCK_ISSUER)
        if stored is not MISSING:
            result = _decode(stored, repeat_action)
            if source.export_revision() != stamp:
                raise PermissionError("source-cycle export changed during clock reuse")
            source.require_active()
            charge_work(1)
            source.ledger.bump(keys.COMMA_SOURCE_CLOCK_CACHE_HITS)
            return result
        result = _fold(source, repeat_action, charge_work, charge_bits)
        if source.export_revision() != stamp:
            raise PermissionError("source-cycle export changed during clock admission")
        source.require_active()
        encoded = _encode(result)
        try:
            # _encode produces only canonical exact integers and tuples.
            lease.put_issued(key, encoded, _CLOCK_ISSUER)
        except BlockContextBudgetExceeded:
            pass
        return result
