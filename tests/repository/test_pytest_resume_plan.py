"""Resumable planning never treats estimates as acceptance evidence."""

from collections.abc import Callable
from pathlib import Path
from typing import cast

import pytest

from devtools.checks.pytest_plan import PARALLEL_SHARD, SERIAL_SHARD
from devtools.checks.pytest_resume_plan import bounded_shards, plan_payload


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
    payload = plan_payload(nodes, weights)
    assert payload["weights"] == dict(sorted(weights.items()))
    assert payload["shards"] == [
        {
            "name": shard.name,
            "mode": shard.mode,
            "nodes": [[node, serial] for node, serial in shard.nodes],
        }
        for shard in shards
    ]


def test_plan_rejects_missing_duplicate_and_overlarge_inputs() -> None:
    node = ("tests/a.py::test_one", False)
    assert bounded_shards((node,), {})[0].nodes == (node,)
    with pytest.raises(ValueError, match="timing"):
        bounded_shards((node,), {node[0]: 0})
    with pytest.raises(ValueError, match="duplicate"):
        bounded_shards((node, node), {node[0]: 1})
    with pytest.raises(ValueError, match="exceeds"):
        bounded_shards((node,), {node[0]: 120_000_001})
    with pytest.raises(ValueError, match="timing"):
        bounded_shards((node,), {node[0]: 1, "tests/x.py::test": 1})
    with pytest.raises(ValueError, match="isolation"):
        bounded_shards(
            (("tests/a.py::test_one", False), ("tests/a.py::test_two", True)),
            {"tests/a.py::test_one": 1, "tests/a.py::test_two": 1},
        )


@pytest.mark.parametrize(
    "overrides",
    ({"process_outcome": "timeout"}, {"cleanup_confirmed": False}),
)
def test_green_junit_never_overrides_failed_guard(
    tmp_path: Path, overrides: dict[str, object]
) -> None:
    import json

    from devtools.checks import test_run_evidence
    from devtools.checks.test_run_evidence import PLAN_FULL
    from devtools.git_source import GitSource
    from tests.support.private_attributes import private_test_attribute

    junit = tmp_path / "all.xml"
    junit.write_text(
        '<testsuite tests="1" failures="0"><testcase name="a"/></testsuite>'
    )
    source = GitSource("commit", "tree", "sha1", False)
    identity = source.as_dict()
    guard: dict[str, object] = {
        "command": [f"--junitxml={junit.resolve()}", "--worker-plan"],
        "outcome": "completed",
        "process_outcome": "completed",
        "child_returncode": 0,
        "cleanup_confirmed": True,
        "git_source_before": identity,
        "git_source_after": identity,
        **overrides,
    }
    manifest = {
        "evidence_mode": "acceptance",
        "outcome": "completed",
        "acceptance_verified": True,
        "cacheable": True,
        "reusable": True,
        "git_source_before": identity,
        "git_source_after": identity,
        "steps": [guard],
    }
    (tmp_path / "manifest.json").write_text(json.dumps(manifest))
    validate = cast(
        Callable[[Path, GitSource, str | None], None],
        private_test_attribute(test_run_evidence, "_validate_acceptance_manifest"),
    )
    with pytest.raises(ValueError, match="unsuccessful aggregate worker guard"):
        validate(junit, source, PLAN_FULL)
