"""Iterative strongly connected components for finite, closed graphs.

This is a graph operation only; callers establish any semantic safety claims.
"""

from __future__ import annotations

from collections.abc import Hashable, Iterable, Mapping
from typing import TypeVar

Node = TypeVar("Node", bound=Hashable)


def cyclic_components(
    graph: Mapping[Node, Iterable[Node]],
) -> tuple[frozenset[Node], ...]:
    """Return cyclic components, including singleton self-loops.

    Every target must be a graph key. Component order follows traversal order;
    callers requiring a canonical order can sort the returned components.
    """
    edges = {node: tuple(targets) for node, targets in graph.items()}
    reverse: dict[Node, list[Node]] = {node: [] for node in edges}
    for source, targets in edges.items():
        for target in targets:
            reverse[target].append(source)

    visited: set[Node] = set()
    order: list[Node] = []
    for source in edges:
        if source in visited:
            continue
        visited.add(source)
        stack = [(source, 0)]
        while stack:
            node, index = stack[-1]
            if index == len(edges[node]):
                stack.pop()
                order.append(node)
                continue
            target = edges[node][index]
            stack[-1] = (node, index + 1)
            if target not in visited:
                visited.add(target)
                stack.append((target, 0))

    assigned: set[Node] = set()
    components: list[frozenset[Node]] = []
    for source in reversed(order):
        if source in assigned:
            continue
        assigned.add(source)
        component = {source}
        pending = [source]
        while pending:
            node = pending.pop()
            for parent in reverse[node]:
                if parent not in assigned:
                    assigned.add(parent)
                    component.add(parent)
                    pending.append(parent)
        if len(component) > 1 or source in edges[source]:
            components.append(frozenset(component))
    return tuple(components)
