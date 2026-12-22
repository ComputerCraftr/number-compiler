"""Deterministic, bounded planning for a future resumable pytest runner.

A plan is only scheduling data: it is not a test receipt or release authority.
"""

from __future__ import annotations

from collections.abc import Mapping

from devtools.checks.pytest_partition import assignment_key
from devtools.checks.pytest_plan import (
    PARALLEL_SHARD,
    SERIAL_SHARD,
    CollectedNode,
    Shard,
)
from devtools.checks.pytest_weights import estimates

_MICROSECONDS = 1_000_000
DEFAULT_GROUP_MICROSECONDS = 105 * _MICROSECONDS
MAX_GROUP_MICROSECONDS = 120 * _MICROSECONDS
_DEFAULT_NODE_MICROSECONDS = _MICROSECONDS


def bounded_shards(
    nodes: tuple[CollectedNode, ...],
    measured_microseconds: Mapping[str, int],
    *,
    target: int = DEFAULT_GROUP_MICROSECONDS,
    maximum: int = MAX_GROUP_MICROSECONDS,
) -> tuple[Shard, ...]:
    """Keep collection order and indivisible keys, using historical hints.

    Cost is a scheduling estimate, not an execution-time guarantee. A real
    runner must still use its standard hard guard and verify each retirement.
    """
    if (
        type(target) is not int
        or type(maximum) is not int
        or not 0 < target <= maximum <= MAX_GROUP_MICROSECONDS
        or not nodes
    ):
        raise ValueError("invalid bounded shard plan")
    seen: set[str] = set()
    order: dict[str, int] = {}
    grouped: dict[tuple[bool, str], list[CollectedNode]] = {}
    key_lanes: dict[str, bool] = {}
    file_lanes: dict[str, bool] = {}
    for node, serial in nodes:
        if (
            type(node) is not str
            or not node.startswith("tests/")
            or "::" not in node
            or type(serial) is not bool
            or node in seen
        ):
            raise ValueError("invalid or duplicate authoritative node")
        seen.add(node)
        order[node] = len(order)
        file = node.partition("::")[0]
        if file_lanes.setdefault(file, serial) != serial:
            raise ValueError("a test file crosses isolation lanes")
        # Serial fixtures remain in one process even when the corresponding
        # case would otherwise be independently schedulable.
        key = file if serial else assignment_key(node)
        previous = key_lanes.setdefault(key, serial)
        if previous != serial:
            raise ValueError("an indivisible assignment key crosses isolation lanes")
        grouped.setdefault((serial, key), []).append((node, serial))
    if any(
        type(cost) is not int or cost <= 0 for cost in measured_microseconds.values()
    ):
        raise ValueError("invalid timing map for the authoritative collection")
    matched = {
        node: cost for node, cost in measured_microseconds.items() if node in seen
    }
    estimated = estimates(tuple(node for node, _ in nodes), matched)
    if not matched:
        estimated = dict.fromkeys(seen, _DEFAULT_NODE_MICROSECONDS)

    groups: list[tuple[bool, list[CollectedNode], int]] = []
    for selected_lane in (False, True):
        for (serial, _key), items in grouped.items():
            if serial != selected_lane:
                continue
            cost = sum(estimated[node] for node, _ in items)
            if cost > maximum:
                raise ValueError("indivisible assignment exceeds the group cap")
            if groups and groups[-1][0] == serial and groups[-1][2] + cost <= target:
                lane, prior, total = groups[-1]
                prior.extend(items)
                groups[-1] = lane, prior, total + cost
            else:
                groups.append((serial, list(items), cost))

    return tuple(
        Shard(
            f"{'serial' if serial else 'worker'}-{index + 1:04d}",
            tuple(sorted(items, key=lambda row: order[row[0]])),
            SERIAL_SHARD if serial else PARALLEL_SHARD,
        )
        for index, (serial, items, _cost) in enumerate(groups)
    )


def plan_payload(
    nodes: tuple[CollectedNode, ...], measured_microseconds: Mapping[str, int]
) -> dict[str, object]:
    """Represent the deterministic plan for an independent origin check."""
    shards = bounded_shards(nodes, measured_microseconds)
    known_nodes = {node for node, _ in nodes}
    return {
        "weights": dict(
            sorted(
                (node, cost)
                for node, cost in measured_microseconds.items()
                if node in known_nodes
            )
        ),
        "shards": [
            {
                "name": shard.name,
                "mode": shard.mode,
                "nodes": [[node, serial] for node, serial in shard.nodes],
            }
            for shard in shards
        ],
    }
