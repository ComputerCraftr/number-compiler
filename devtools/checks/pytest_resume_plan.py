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

_MICROSECONDS = 1_000_000
DEFAULT_GROUP_MICROSECONDS = 105 * _MICROSECONDS
MAX_GROUP_MICROSECONDS = 120 * _MICROSECONDS


def bounded_shards(
    nodes: tuple[CollectedNode, ...],
    measured_microseconds: Mapping[str, int],
    *,
    target: int = DEFAULT_GROUP_MICROSECONDS,
    maximum: int = MAX_GROUP_MICROSECONDS,
) -> tuple[Shard, ...]:
    """Keep collection order and indivisible keys, and refuse unknown costs.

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
        cost = measured_microseconds.get(node)
        if type(cost) is not int or cost <= 0:
            raise ValueError(f"missing valid cost for {node}")
        key = assignment_key(node)
        previous = key_lanes.setdefault(key, serial)
        if previous != serial:
            raise ValueError("an indivisible assignment key crosses isolation lanes")
        grouped.setdefault((serial, key), []).append((node, serial))
    if set(measured_microseconds) != seen:
        raise ValueError("timing map does not match the authoritative collection")

    groups: list[tuple[bool, list[CollectedNode], int]] = []
    for (serial, _key), items in grouped.items():
        cost = sum(measured_microseconds[node] for node, _ in items)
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
