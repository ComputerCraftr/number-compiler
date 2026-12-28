"""Independent reachability checks for the developer SCC primitive."""

from __future__ import annotations

from itertools import product

import pytest

from devtools.checks.repository_policy import policy_cycles
from number_compiler.arithmetic.automata.strong_components import cyclic_components


def _reachable(graph: dict[int, tuple[int, ...]], start: int) -> set[int]:
    reached = {start}
    frontier = [start]
    while frontier:
        for target in graph[frontier.pop()]:
            if target not in reached:
                reached.add(target)
                frontier.append(target)
    return reached


def _reachability_oracle(graph: dict[int, tuple[int, ...]]) -> set[frozenset[int]]:
    reachable = {node: _reachable(graph, node) for node in graph}
    return {
        frozenset(
            other
            for other in graph
            if other in reachable[node] and node in reachable[other]
        )
        for node in graph
        if node in graph[node]
        or any(
            other != node and other in reachable[node] and node in reachable[other]
            for other in graph
        )
    }


def test_three_vertex_graphs_match_independent_reachability() -> None:
    edges = tuple(product(range(3), repeat=2))
    for mask in range(1 << len(edges)):
        graph = {
            node: tuple(
                target
                for index, (source, target) in enumerate(edges)
                if source == node and mask & (1 << index)
            )
            for node in range(3)
        }
        expected = _reachability_oracle(graph)
        assert set(cyclic_components(graph)) == expected
        named = {str(node): set(map(str, edges)) for node, edges in graph.items()}
        assert policy_cycles(named) == tuple(
            sorted(tuple(sorted(map(str, group))) for group in expected)
        )


def test_self_loops_separate_cycles_and_policy_order() -> None:
    graph: dict[str, set[str]] = {"z": {"z"}, "b": {"a"}, "a": {"b"}, "x": set()}
    assert policy_cycles(graph) == (("a", "b"), ("z",))
    result = set(cyclic_components(graph))
    assert result != {frozenset({"a", "b"})}  # Dropping a self-loop is wrong.
    assert result != {frozenset({"a", "b", "z"})}  # Unrelated cycles cannot merge.
    assert cyclic_components({(1, 2): ((1, 2),), (3, 4): ()}) == (frozenset({(1, 2)}),)


def test_graph_with_an_unregistered_target_fails_closed() -> None:
    with pytest.raises(KeyError):
        cyclic_components({"a": ("missing",)})


def test_policy_graph_is_iterative_and_requires_declared_targets() -> None:
    size = 5000
    graph = {str(i): {str((i + 1) % size)} for i in range(size)}
    assert policy_cycles(graph) == (tuple(sorted(graph)),)
    del graph["0"]
    with pytest.raises(ValueError, match="declared vertex"):
        policy_cycles(graph)
