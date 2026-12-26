"""Bounded SCC diagnostics for the two-face boundary overapproximation."""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product

from number_compiler.arithmetic.automata.strong_components import cyclic_components
from number_compiler.sequences.double_reverse.boundary_cycles import (
    Edge,
    boundary_steps,
)

STATE_BOUND = 9_000
EDGE_BOUND = 2 * STATE_BOUND
# A conservative quadratic comparison allowance covers canonical sorting, as
# well as graph construction, both traversals, exit scans and serialization.
WORK_BOUND = 2 * STATE_BOUND * STATE_BOUND + 20 * (STATE_BOUND + EDGE_BOUND)


class SCCBudgetExceeded(ValueError):
    """The complete candidate graph cannot be acquired within its caps."""


@dataclass(frozen=True, slots=True)
class BoundaryComponent:
    identifier: int
    states: tuple[Edge, ...]
    exits: tuple[tuple[Edge, Edge], ...]


@dataclass(frozen=True, slots=True)
class BoundaryGraphObservation:
    states: int
    edges: int
    shrinking_frontiers: int
    components: tuple[BoundaryComponent, ...]
    state_bound: int = STATE_BOUND
    edge_bound: int = EDGE_BOUND
    work_bound: int = WORK_BOUND
    physical_repeat_certified: bool = False


def boundary_graph_observation(
    *, max_states: int, max_edges: int, max_work: int
) -> BoundaryGraphObservation:
    """Inspect the complete nonshrinking graph after conservative admission."""
    if any(
        type(cap) is not int or cap < 0 for cap in (max_states, max_edges, max_work)
    ):
        raise ValueError("SCC budgets must be nonnegative integers")
    if STATE_BOUND > max_states or EDGE_BOUND > max_edges or WORK_BOUND > max_work:
        raise SCCBudgetExceeded("candidate graph exceeds state, edge or work budget")
    relations = {
        (a, b, y, z): boundary_steps((a, b, y, z))
        for a, b, y, z in product(range(10), repeat=4)
        if a > 0
    }
    graph = {
        node: tuple(step.target for step in relation.steps)
        for node, relation in relations.items()
    }
    components = sorted(
        cyclic_components(graph), key=lambda group: (-len(group), sorted(group))
    )
    groups = tuple(
        BoundaryComponent(
            identifier,
            tuple(sorted(component)),
            tuple(
                (source, target)
                for source in sorted(component)
                for target in graph[source]
                if target not in component
            ),
        )
        for identifier, component in enumerate(components)
    )
    return BoundaryGraphObservation(
        len(graph),
        sum(map(len, graph.values())),
        sum(relation.shrinking_frontier for relation in relations.values()),
        groups,
    )
