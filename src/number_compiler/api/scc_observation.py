"""Bounded candidate graph observation and source-scoped guard evidence."""

from __future__ import annotations

from dataclasses import asdict
from typing import TYPE_CHECKING

from number_compiler.api.output_schema import JsonValue
from number_compiler.api.query_types import (
    CollatzTermQuery,
    DoubleReverseTermQuery,
    FiveReverseTermQuery,
    ReverseAddTermQuery,
)

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext


def observation(context: QueryContext) -> dict[str, JsonValue]:
    """Observe a graph only on explicit demand; source guard is a separate result."""
    query = context.request.execution
    if isinstance(query, (CollatzTermQuery, ReverseAddTermQuery)):
        from number_compiler.api.border_graph_observation import border_observation

        return border_observation(query)
    if not isinstance(query, (DoubleReverseTermQuery, FiveReverseTermQuery)):
        raise TypeError("SCC observation requires a registered reversal source")
    source: dict[str, JsonValue] = {
        "status": "unavailable",
        "reason": "no admitted literal seed guard at this tick or within the source-bit budget",
    }
    admitted_prefix: int | None = None
    if query.index == 0 and query.seed.bit_length() <= min(query.max_state_bits, 4096):
        if isinstance(query, DoubleReverseTermQuery):
            from number_compiler.sequences.double_reverse.boundary_cycles import (
                boundary_steps,
                candidate_component,
                width_change,
            )
            from number_compiler.sequences.double_reverse.temporal_carry_safety import (
                lift_from_digits,
            )

            digits = str(query.seed)
            if len(digits) >= 5:
                border = lift_from_digits(digits)
                relation = boundary_steps(border.edge)
                selected = next(
                    (
                        step
                        for step in relation.steps
                        if step.inward_carry in (None, border.forced_inward_carry)
                    ),
                    None,
                )
                if selected is None and not relation.shrinking_frontier:
                    raise ValueError("literal carry outside the two-face relation")
                source = {
                    "shrinking_frontier": relation.shrinking_frontier,
                    "width_delta": width_change(digits),
                    "selected_edge": None if selected is None else asdict(selected),
                    "status": "available",
                    "scope": "literal seed border",
                    "high": list(border.high),
                    "low": list(border.low),
                    "candidate_component": candidate_component(border.edge),
                    "repeat_certified": False,
                }
        else:
            from number_compiler.sequences.five_reverse.prefix_guard import (
                source_prefix_after_two,
            )

            guard = (
                source_prefix_after_two(
                    query.seed, 3, max_state_bits=query.max_state_bits
                )
                if query.max_steps >= 2
                else None
            )
            if guard is not None and guard.source_width is not None:
                admitted_prefix = query.seed // 10 ** (guard.source_width - 3)
                source = {
                    "status": "available",
                    "scope": "literal seed finite two-step prefix",
                    "guard": asdict(guard),
                    "repeat_certified": False,
                }
    if isinstance(query, DoubleReverseTermQuery):
        from number_compiler.sequences.double_reverse.boundary_graph_observation import (
            EDGE_BOUND,
            STATE_BOUND,
            WORK_BOUND,
            boundary_graph_observation,
        )

        candidate: dict[str, JsonValue] = asdict(
            boundary_graph_observation(
                max_states=STATE_BOUND, max_edges=EDGE_BOUND, max_work=WORK_BOUND
            )
        )
        candidate["scope"] = "candidate nonshrinking two-face graph"
    else:
        if admitted_prefix is None:
            candidate = {
                "scope": "conditional projected prefix menu",
                "reason": "literal source guard did not admit a three-digit prefix",
                "physical_repeat_certified": False,
            }
        else:
            from number_compiler.sequences.five_reverse.prefix_graph_observation import (
                EDGE_BOUND,
                STATE_BOUND,
                WORK_BOUND,
                prefix_graph_observation,
            )

            candidate = asdict(
                prefix_graph_observation(
                    admitted_prefix,
                    max_states=STATE_BOUND,
                    max_edges=EDGE_BOUND,
                    max_work=WORK_BOUND,
                )
            )
            candidate["scope"] = "conditional projected prefix menu"
    return {
        "candidate": candidate,
        "source_guard": source,
        "execution_authority": False,
    }
