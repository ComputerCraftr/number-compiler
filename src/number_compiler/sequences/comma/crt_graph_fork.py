"""Recover an admitted ordered fork from adjacent checked graph vertices."""

from __future__ import annotations

from typing import TYPE_CHECKING, NamedTuple

from number_compiler.sequences.comma.crt_source_geometry import Chart
from number_compiler.sequences.comma.source_cycle_candidate import SourceCycleRow
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_EXPONENT,
    PERIOD,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.crt_weighted_clock import GuardedCycle


class GraphFork(NamedTuple):
    root_phase: int
    root_chart: Chart
    stop_phase: int
    next_chart: Chart
    row: SourceCycleRow


def graph_fork(data: GuardedCycle, index: int) -> GraphFork:
    """Decode one fork from the source-bound, chronologically ordered graph."""
    if not 0 <= index < len(data.graph):
        raise PermissionError("CRT fork has no ordered source row")
    root_phase, root_chart = data.graph[index]
    stop_phase, next_chart = data.graph[(index + 1) % len(data.graph)]
    if index + 1 == len(data.graph):
        stop_phase += PERIOD
    kind, leading, coordinate = root_chart
    child_kind, child_leading, child_coordinate = next_chart
    if (
        kind not in ("Near", "Entry")
        or child_kind not in ("Near", "Entry")
        or coordinate != int(kind == "Near")
        or child_coordinate != int(child_kind == "Near")
        or not 0 <= root_phase <= stop_phase <= PERIOD
    ):
        raise PermissionError("CRT ordered vertices have a foreign fork port")
    row = SourceCycleRow(
        "N" if kind == "Near" else "Z",
        leading + int(kind == "Near"),
        (root_phase + ORIGIN_EXPONENT) % PERIOD,
        stop_phase - root_phase,
        child_leading + int(child_kind == "Near"),
        "N" if child_kind == "Near" else "Z",
    )
    return GraphFork(root_phase, root_chart, stop_phase, next_chart, row)
