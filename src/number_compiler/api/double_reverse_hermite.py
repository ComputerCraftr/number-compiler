"""Publish an ordered Hermite readout from an admitted joined boundary."""

from typing import TYPE_CHECKING

from number_compiler.api.cli_types import DoubleReverseObservationOptions
from number_compiler.api.observation_adapters import publish_observation
from number_compiler.api.observation_types import ObservationId, OutputStatus
from number_compiler.api.query_types import DoubleReverseTermQuery
from number_compiler.api.reverse_payloads import DoubleReverseTermPayload
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.output_schema import JsonValue


def _unavailable(context: "QueryContext", reason: str) -> dict[str, "JsonValue"]:
    return publish_observation(
        context,
        ObservationId.SPATIAL_HERMITE,
        {"status": OutputStatus.UNAVAILABLE.value, "reason": reason},
    )


def observe(context: "QueryContext") -> dict[str, "JsonValue"]:
    options = context.request.observations
    if not isinstance(options, DoubleReverseObservationOptions):
        raise TypeError("double-reversal Hermite requires its typed source")
    from number_compiler.sequences.double_reverse.hermite_band_graph import (
        FIRST_INDEX,
        LAST_INDEX,
    )
    from number_compiler.sequences.double_reverse.shared_band_compiler import (
        PARENT_WIDTH,
    )

    start, count = options.spatial_band_start, options.spatial_band_count
    if (
        start < PARENT_WIDTH + FIRST_INDEX + 1
        or start + count > PARENT_WIDTH + LAST_INDEX + 1
    ):
        return _unavailable(
            context, "requested band lies outside the joined source action"
        )

    query = context.request.execution
    if not isinstance(query, DoubleReverseTermQuery):
        raise TypeError("double-reversal Hermite requires a typed term query")
    if query.index > query.max_steps:
        return _unavailable(context, "joined source exceeds its physical step budget")
    # A reflected multiplication grows by at most one decimal digit per tick.
    # The fixed-point coefficient bounds log10(2) from above.
    max_width = 1 + query.seed.bit_length() * 30103 // 100000 + query.index
    if query.seed == 0 or max_width <= PARENT_WIDTH + 46:
        return _unavailable(context, "source lacks a complete joined collar")

    payload = context.term.payload
    if not isinstance(payload, DoubleReverseTermPayload):
        raise TypeError("double-reversal Hermite requires its source-owned term")
    term = payload.term
    try:
        term.prepare_endpoint()
        root = term.issued_completed_endpoint_root()
        if (
            root is None
            or term.temporal_engine.arena.nodes[root].length <= PARENT_WIDTH + 46
        ):
            return _unavailable(context, "source lacks a complete joined collar")
        from number_compiler.sequences.double_reverse.reflected_boundary_return import (
            prepare_shared_band_parent,
        )

        with prepare_shared_band_parent(term) as parent:
            with parent.prepare_hermite_band() as action:
                jet = action.read_hermite(term.generation, start, start + count)
                work = {
                    "states": action.checked_states,
                    "inlet_checks": action.checked_edges,
                    "packed_transitions": action.packed_transition_evaluations,
                }
    except BlockContextBudgetExceeded:
        return _unavailable(context, "joined source action exceeds its resource budget")
    return publish_observation(
        context,
        ObservationId.SPATIAL_HERMITE,
        {
            "radix": 10,
            "start": start,
            "count": count,
            "order": "units-first",
            "coordinate": "z=y-1",
            "modulus": 16,
            "coefficients": jet.jet[:2],
            "work": work,
        },
    )
