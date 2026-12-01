"""CLI boundary for a source-issued Comma Entry address."""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass

from number_compiler.api.cli_types import PresentationOptions
from number_compiler.api.json_output import json_integers
from number_compiler.api.observation_types import IndexUnit, OutputFormat
from number_compiler.api.output_schema import JsonValue, query_result
from number_compiler.arithmetic.contracts.input_validation import require_integer


@dataclass(frozen=True, slots=True)
class CommaEntryRequest:
    cycles: int
    offset: int | tuple[int, int, int]
    band: tuple[int, int] | None
    presentation: PresentationOptions
    max_states: int
    max_work: int
    metrics_requested: bool

    def __post_init__(self) -> None:
        require_integer(self.cycles, "Entry wrap count", 0)
        require_integer(self.max_states, "--max-comma-states", 1)
        require_integer(self.max_work, "--max-comma-work", 1)
        if isinstance(self.offset, int):
            require_integer(self.offset, "Entry offset", 0)
        else:
            coefficient, exponent, collar = self.offset
            require_integer(coefficient, "Entry offset coefficient", 0)
            require_integer(exponent, "Entry offset exponent", 0)
            require_integer(collar, "Entry offset collar")
        if self.band is not None:
            first, count = self.band
            require_integer(first, "Entry band start", 0)
            require_integer(count, "Entry band width", 1, self.max_states)
        if (
            self.presentation.output_base != 10
            or self.presentation.format is OutputFormat.SYMBOLIC
        ):
            raise ValueError("Entry addresses support decimal value and JSON formats")
        if (
            self.presentation.no_value
            and self.band is None
            and not self.metrics_requested
        ):
            raise ValueError(
                "an Entry address must request a value, a band, or metrics"
            )

    @property
    def index(self) -> dict[str, JsonValue]:
        offset: JsonValue
        if isinstance(self.offset, int):
            offset = self.offset
        else:
            coefficient, exponent, collar = self.offset
            offset = {
                "coefficient": coefficient,
                "exponent": exponent,
                "collar": collar,
            }
        return {"encoding": "comma-entry", "wraps": self.cycles, "offset": offset}


def _metrics(
    counters: dict[str, object], index: dict[str, JsonValue]
) -> dict[str, JsonValue]:
    from number_compiler.resources.temporal_diagnostic_records import (
        METRICS_SCHEMA_VERSION,
    )

    return json_integers(
        {
            "schema_version": METRICS_SCHEMA_VERSION,
            "family": "comma",
            "kind": "metrics",
            "index": index,
            "index_unit": IndexUnit.OEIS_INDEX.value,
            "status": "available",
            "execution_metrics": counters,
            "execution_metrics_scope": "current_query_ledger_snapshot",
        }
    )


def execute_comma_entry(request: CommaEntryRequest, *, shared_cache: bool) -> int:
    from number_compiler.resources.temporal_diagnostics import (
        collect_temporal_diagnostics_snapshot,
        temporal_diagnostics_json,
    )
    from number_compiler.sequences.comma.cycle_entry_readout import ScaledEntryOffset
    from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm

    offset = request.offset
    owner = RankFreeCommaTerm.from_cycle_entry(
        request.cycles,
        ScaledEntryOffset(0, 0, offset)
        if isinstance(offset, int)
        else ScaledEntryOffset(*offset),
        max_states=request.max_states,
        max_work=request.max_work,
        shared_cache=shared_cache,
    )
    value = None
    info: dict[str, dict[str, JsonValue]] = {}
    refused = owner is None
    if owner is None:
        info["safety.certificate"] = {
            "status": "unknown",
            "reason": "no certified Entry prefix covers this address",
        }
    else:
        try:
            if request.band is not None:
                first, count = request.band
                info["spatial.decimal-band"] = json_integers(
                    {
                        "status": "available",
                        "start": first,
                        "count": count,
                        "digit_order": "units-first",
                        "digits": owner.read_digit_band(first, count),
                    }
                )
            elif not request.presentation.no_value:
                value = owner.render_decimal(
                    max_bits=request.presentation.max_output_bits
                )
                if value is None:
                    raise ValueError(
                        "Entry decimal rendering exceeds its guarded output scope"
                    )
            if request.metrics_requested:
                snapshot = collect_temporal_diagnostics_snapshot(owner.ledger)
                info["metrics"] = _metrics(
                    temporal_diagnostics_json(snapshot), request.index
                )
        finally:
            owner.close()
    if request.presentation.format is OutputFormat.JSON:
        print(
            json.dumps(
                json_integers(
                    query_result(
                        family="comma",
                        index=request.index,
                        index_unit=IndexUnit.OEIS_INDEX.value,
                        output_base=10,
                        value=value,
                        info=info,
                    )
                ),
                sort_keys=True,
            )
        )
    else:
        if value is not None:
            print(value)
        if info:
            print(json.dumps(json_integers(info), sort_keys=True), file=sys.stderr)
    return 3 if refused else 0
