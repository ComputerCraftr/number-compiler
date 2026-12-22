"""Resumable planning never treats estimates as acceptance evidence."""

import pytest

from devtools.checks.pytest_plan import PARALLEL_SHARD, SERIAL_SHARD
from devtools.checks.pytest_resume_plan import bounded_shards


def test_bounded_plan_preserves_keys_lanes_and_coverage() -> None:
    nodes = (
        ("tests/a.py::test_first", False),
        ("tests/b.py::test_one", False),
        ("tests/a.py::test_second", False),
        ("tests/c.py::test_serial", True),
    )
    weights = {node: 30_000_000 for node, _ in nodes}
    shards = bounded_shards(nodes, weights)
    assert shards[0].nodes == nodes[:3]
    assert [shard.mode for shard in shards] == [PARALLEL_SHARD, SERIAL_SHARD]
    assert {node for shard in shards for node, _ in shard.nodes} == {
        node for node, _ in nodes
    }
    assert sum(len(shard.nodes) for shard in shards) == len(nodes)


def test_plan_rejects_missing_duplicate_and_overlarge_inputs() -> None:
    node = ("tests/a.py::test_one", False)
    with pytest.raises(ValueError, match="missing"):
        bounded_shards((node,), {})
    with pytest.raises(ValueError, match="duplicate"):
        bounded_shards((node, node), {node[0]: 1})
    with pytest.raises(ValueError, match="exceeds"):
        bounded_shards((node,), {node[0]: 120_000_001})
    with pytest.raises(ValueError, match="match"):
        bounded_shards((node,), {node[0]: 1, "tests/x.py::test": 1})
    with pytest.raises(ValueError, match="isolation"):
        bounded_shards(
            (("tests/a.py::test_one", False), ("tests/a.py::test_two", True)),
            {"tests/a.py::test_one": 1, "tests/a.py::test_two": 1},
        )
