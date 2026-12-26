"""Bounded conditional three-digit prefix menu, without physical repeat authority."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass

from number_compiler.arithmetic.automata.strong_components import cyclic_components
from number_compiler.sequences.five_reverse.prefix_guard import prefix_transition

STATE_BOUND = 900
EDGE_BOUND = 10 * STATE_BOUND
WORK_BOUND = 2 * STATE_BOUND * STATE_BOUND + 30 * (STATE_BOUND + EDGE_BOUND)


class PrefixGraphBudgetExceeded(ValueError):
    """The whole conditional menu was not admitted within the graph caps."""


@dataclass(frozen=True, slots=True)
class PrefixComponent:
    identifier: int
    states: tuple[int, ...]
    exits: tuple[tuple[int, int], ...]
    frontiers: tuple[tuple[int, int], ...]


@dataclass(frozen=True, slots=True)
class PrefixGraphObservation:
    initial: int
    states: int
    edges: int
    frontiers: tuple[tuple[int, int], ...]
    components: tuple[PrefixComponent, ...]
    state_bound: int = STATE_BOUND
    edge_bound: int = EDGE_BOUND
    work_bound: int = WORK_BOUND
    physical_repeat_certified: bool = False


def prefix_graph_observation(
    prefix: int, *, max_states: int, max_edges: int, max_work: int
) -> PrefixGraphObservation:
    """Explore all two-inlet/five-carry choices from a three-digit prefix."""
    if type(prefix) is not int or not 100 <= prefix <= 999:
        raise ValueError("conditional prefix must be a three-digit integer")
    if any(
        type(cap) is not int or cap < 0 for cap in (max_states, max_edges, max_work)
    ):
        raise ValueError("SCC budgets must be nonnegative integers")
    if STATE_BOUND > max_states or EDGE_BOUND > max_edges or WORK_BOUND > max_work:
        raise PrefixGraphBudgetExceeded(
            "conditional menu exceeds state, edge or work budget"
        )
    pending = deque([prefix])
    seen = {prefix}
    graph: dict[int, tuple[int, ...]] = {}
    frontiers: list[tuple[int, int]] = []
    while pending:
        node = pending.popleft()
        targets: list[int] = []
        for inlet in (0, 1):
            step = prefix_transition(node, 3, inlet)
            if step is None:
                frontiers.append((node, inlet))
                continue
            for target in step.per_carry:
                if not 100 <= target <= 999:
                    raise ValueError("conditional menu returned an invalid prefix")
                targets.append(target)
                if target not in seen:
                    seen.add(target)
                    pending.append(target)
        graph[node] = tuple(targets)
    components = sorted(
        cyclic_components(graph), key=lambda group: (-len(group), sorted(group))
    )
    groups = tuple(
        PrefixComponent(
            identifier,
            tuple(sorted(component)),
            tuple(
                (node, target)
                for node in sorted(component)
                for target in graph[node]
                if target not in component
            ),
            tuple((node, inlet) for node, inlet in frontiers if node in component),
        )
        for identifier, component in enumerate(components)
    )
    return PrefixGraphObservation(
        prefix, len(graph), sum(map(len, graph.values())), tuple(frontiers), groups
    )
