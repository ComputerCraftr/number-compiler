"""Finite 91-entry cross-check, separate from global Isabelle admission.

The executable chart and ordered liveness computation reproduce the proposed root
boundary. This module supplies no runtime certificate or infinite-path theorem.
"""

from __future__ import annotations

from dataclasses import dataclass

from devtools.experiments.comma.comma_semantic_quotients import (
    CommaFutureGraph,
    bounded_chart_walk,
    ordered_live_states,
)
from number_compiler.sequences.comma.boundary_chart import (
    PERIOD,
    BoundaryChart,
)
from number_compiler.sequences.comma.boundary_quotient import BoundaryState


@dataclass(frozen=True, slots=True)
class CommaRootEntry:
    offset: int
    exponent_gain: int
    fork_a: int | None
    child_live: tuple[bool, bool] | None
    chart_visits: int

    @property
    def future_open(self) -> bool:
        return self.child_live is not None and any(self.child_live)


def audit_root_entries(graph: CommaFutureGraph) -> tuple[CommaRootEntry, ...]:
    """Check every possible first crossing of 10**5, including all alternatives.

    A shared developer-audit chart bound and the command-level validation
    guard bound runtime; exhausting either yields no partial table and is
    never interpreted as a losing verdict. The result retains liveness
    for both ordered children, not a greedy choice.
    """
    live = ordered_live_states(graph.transitions)
    indices = {state: index for index, state in enumerate(graph.states)}
    rows: list[CommaRootEntry] = []
    for offset in range(91):
        start = BoundaryChart("entry", 1, 0, offset)
        visits = 0
        terminal_found = False
        for chart, move in bounded_chart_walk(start, 5):
            visits += 1
            if move.next_chart is not None:
                continue
            children = None
            if move.fork_a is not None:
                phase = (5 + chart.delta) % PERIOD
                children = (
                    indices[BoundaryState("N", move.fork_a, phase)] in live,
                    indices[BoundaryState("Z", move.fork_a, phase)] in live,
                )
            rows.append(
                CommaRootEntry(offset, chart.delta, move.fork_a, children, visits)
            )
            terminal_found = True
            break
        if not terminal_found:
            raise AssertionError("bounded comma chart walk returned without terminal")
    return tuple(rows)
