"""Reuse checked source-cycle clock summaries under the existing process lease."""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from typing import TYPE_CHECKING, Final

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.resources.process_cache import MISSING
from number_compiler.sequences.comma.boundary_quotient import AffineWeight
from number_compiler.sequences.comma.source_clock_locator import source_clock_at_entry
from number_compiler.sequences.comma.source_cycle_index import INDEX_SHA256
from number_compiler.sequences.comma.source_sector_candidate import EntrySector

if TYPE_CHECKING:
    from number_compiler.sequences.comma.source_cycle_store import _IndexedSourceCycle

Clock = (
    tuple[AffineWeight, int, EntrySector]
    | tuple[AffineWeight, int, EntrySector, Fraction, Fraction]
)
Charge = Callable[[int], None]
_CLOCK_ISSUER = object()
_CLOCK_VERSION: Final[str] = "comma-source-entry-clock-v1"


def _encode(clock: Clock) -> tuple[object, ...]:
    weight, exponent, sector = clock[:3]
    fields: tuple[object, ...] = (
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
    if type(record) is not tuple or len(record) != (18 if repeat_action else 14):
        raise PermissionError("shared Entry clock has invalid shape")
    if any(type(value) is not int for value in record[:12]):
        raise PermissionError("shared Entry clock has invalid fields")
    if (
        type(record[12]) is not tuple
        or type(record[13]) is not tuple
        or any(type(value) is not int for value in (*record[12], *record[13]))
    ):
        raise PermissionError("shared Entry clock has invalid displacement")
    weight = AffineWeight(record[0], record[1], record[2])
    if (weight.numerator_scale, weight.numerator_offset, weight.denominator) != record[
        :3
    ] or record[3] != 929:
        raise PermissionError("shared Entry clock has invalid origin")
    sector = EntrySector(*record[4:14])
    if (sector.leading, sector.delta, sector.offset, sector.phase) != (1, 0, 3, 5):
        raise PermissionError("shared Entry clock has a foreign sector")
    if not repeat_action:
        return weight, 929, sector
    if any(type(value) is not int for value in record[14:]):
        raise PermissionError("shared Entry cycle clock has invalid fields")
    if record[15] <= 0 or record[17] <= 0:
        raise PermissionError("shared Entry cycle clock has invalid denominator")
    scale = Fraction(record[14], record[15])
    constant = Fraction(record[16], record[17])
    if (
        scale.numerator,
        scale.denominator,
        constant.numerator,
        constant.denominator,
    ) != record[14:]:
        raise PermissionError("shared Entry cycle clock is not canonical")
    return weight, 929, sector, scale, constant


def _fold(
    source: _IndexedSourceCycle,
    repeat_action: bool,
    charge_work: Charge,
    charge_bits: Charge,
) -> Clock:
    return source_clock_at_entry(
        prefix_cut=lambda cut: source._cut_prefix(cut, None, charge_work, charge_bits),
        prelude=lambda number, pos: source._round((5 + number, pos), charge_work),
        cycle=lambda: source._load_cycle(charge_work),
        rounds_for=lambda row, pos: source._rounds_for(row, pos, charge_work),
        charge_work=charge_work,
        charge_bits=charge_bits,
        repeat_action=repeat_action,
    )


def issued_source_clock(
    source: _IndexedSourceCycle,
    *,
    repeat_action: bool,
    charge_work: Charge,
    charge_bits: Charge,
) -> Clock:
    """Issue one summary or reuse a release- and file-revision-bound summary."""
    from number_compiler.sequences.comma.source_cycle_store import _file_revision

    source.require_active()
    cache = source._cache
    if cache is None or not cache.enabled:
        return _fold(source, repeat_action, charge_work, charge_bits)
    with source._open_export() as reader:
        source._require_export_size(reader)
        stamp = _file_revision(reader)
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
            with source._open_export() as reader:
                source._require_export_size(reader)
                if _file_revision(reader) != stamp:
                    raise PermissionError(
                        "source-cycle export changed during clock reuse"
                    )
            source.require_active()
            charge_work(1)
            source.ledger.bump(keys.COMMA_SOURCE_CLOCK_CACHE_HITS)
            return result
        result = _fold(source, repeat_action, charge_work, charge_bits)
        with source._open_export() as reader:
            source._require_export_size(reader)
            if _file_revision(reader) != stamp:
                raise PermissionError(
                    "source-cycle export changed during clock admission"
                )
        source.require_active()
        encoded = _encode(result)
        try:
            # _encode produces only canonical exact integers and tuples.
            lease.put_issued(key, encoded, _CLOCK_ISSUER)  # type: ignore[arg-type]
        except BlockContextBudgetExceeded:
            pass
        return result
