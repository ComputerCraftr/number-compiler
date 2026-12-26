"""Bounded shard reports require complete, ordered, separately guarded evidence."""

from __future__ import annotations

import json
import xml.etree.ElementTree as ET
from collections.abc import Callable
from pathlib import Path

import pytest

from devtools.checks import test_run_evidence as evidence
from devtools.checks.host_platform import host_platform
from devtools.checks.pytest_plan import PARALLEL_SHARD, SERIAL_SHARD, Shard
from devtools.checks.pytest_shard_completion import COVERAGE_MODE, validate_and_merge
from devtools.git_source import GitSource


def _write_attempt(root: Path, shard: Shard, source: GitSource) -> None:
    root.mkdir()
    (root / "selection.json").write_text(json.dumps(shard.nodes))
    wrapper = ET.Element("testsuites")
    suite = ET.SubElement(
        wrapper,
        "testsuite",
        tests=str(len(shard.nodes)),
        failures="0",
        errors="0",
        skipped="0",
    )
    props = ET.SubElement(suite, "properties")
    values = {
        evidence.GIT_COMMIT_BEFORE: source.commit,
        evidence.GIT_COMMIT_AFTER: source.commit,
        evidence.GIT_TREE_BEFORE: source.tree,
        evidence.GIT_TREE_AFTER: source.tree,
        evidence.GIT_OBJECT_FORMAT_BEFORE: source.object_format,
        evidence.GIT_OBJECT_FORMAT_AFTER: source.object_format,
        evidence.GIT_DIRTY_BEFORE: "false",
        evidence.GIT_DIRTY_AFTER: "false",
        evidence.PROVENANCE_MODE: "acceptance",
        evidence.EXECUTION_MODE: shard.mode,
        evidence.HOST_CAPABILITIES: host_platform().manifest(),
        evidence.MANIFEST: json.dumps([n for n, _ in shard.nodes]),
    }
    for key, value in values.items():
        ET.SubElement(props, "property", name=key, value=value)
    lines = [json.dumps({"phase": "collection", "selected_items": len(shard.nodes)})]
    for node, _ in shard.nodes:
        case = ET.SubElement(suite, "testcase", time="0.01")
        cp = ET.SubElement(case, "properties")
        ET.SubElement(cp, "property", name=evidence.NODE_ID, value=node)
        lines.extend(
            json.dumps({"nodeid": node, "phase": phase, "outcome": "passed"})
            for phase in ("setup", "call", "teardown")
        )
    lines.append(
        json.dumps({"status": "finished", "exitstatus": 0, "truncated": False})
    )
    (root / "all.phases.jsonl").write_text("\n".join(lines) + "\n")
    ET.ElementTree(wrapper).write(root / "all.xml", encoding="utf-8")


@pytest.fixture
def sample(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[
    Path,
    tuple[Shard, ...],
    tuple[Path, ...],
    Callable[[Path], None],
    Callable[[Path, Shard], None],
]:
    source = GitSource("commit", "tree", "sha1", False)

    def fixture_source(_root: Path) -> GitSource:
        return source

    monkeypatch.setattr(evidence, "git_source", fixture_source)
    monkeypatch.setattr(
        "devtools.checks.pytest_shard_completion.git_source", fixture_source
    )
    rows = (
        ("tests/a.py::test_1", False),
        ("tests/b.py::test_1", True),
        ("tests/a.py::test_2", False),
    )
    collection = tmp_path / "nodes.json"
    collection.write_text(json.dumps(rows))
    shards = (
        Shard("worker-0001", (rows[0], rows[2]), PARALLEL_SHARD),
        Shard("serial-0002", (rows[1],), SERIAL_SHARD),
    )
    attempts = (tmp_path / "attempt-1", tmp_path / "attempt-2")
    for path, shard in zip(attempts, shards, strict=True):
        _write_attempt(path, shard, source)
    initial = evidence.file_sha256(collection)
    artifact_hashes = {
        (p, name): evidence.file_sha256(p / name)
        for p in attempts
        for name in ("selection.json", "all.xml", "all.phases.jsonl")
    }

    def collection_origin(path: Path) -> None:
        if path != collection or evidence.file_sha256(path) != initial:
            raise ValueError("untrusted collection origin")

    def shard_origin(path: Path, shard: Shard) -> None:
        if path not in attempts or shard != shards[attempts.index(path)]:
            raise ValueError("untrusted shard origin")
        if any(
            evidence.file_sha256(path / name) != artifact_hashes[path, name]
            for name in ("selection.json", "all.xml", "all.phases.jsonl")
        ):
            raise ValueError("changed shard artifact")

    return collection, shards, attempts, collection_origin, shard_origin


def test_complete_coverage_keeps_authoritative_order_and_is_not_release(
    sample: tuple[
        Path,
        tuple[Shard, ...],
        tuple[Path, ...],
        Callable[[Path], None],
        Callable[[Path, Shard], None],
    ],
    tmp_path: Path,
) -> None:
    collection, shards, attempts, verify_collection, verify_origin = sample
    output = tmp_path / "coverage.xml"
    result = validate_and_merge(
        tmp_path,
        collection,
        shards,
        attempts,
        output,
        verify_collection=verify_collection,
        verify_origin=verify_origin,
    )
    assert (result.tests, result.shards) == (3, 2)
    suite = ET.parse(output).find("testsuite")
    assert suite is not None and suite.get("time") is None
    mode = suite.find(f"./properties/property[@name='{evidence.EXECUTION_MODE}']")
    assert mode is not None and mode.get("value") == COVERAGE_MODE
    observed: list[str | None] = []
    for case in suite.findall("testcase"):
        node = case.find(f"./properties/property[@name='{evidence.NODE_ID}']")
        assert node is not None
        observed.append(node.get("value"))
    assert observed == [
        "tests/a.py::test_1",
        "tests/b.py::test_1",
        "tests/a.py::test_2",
    ]
    with pytest.raises(ValueError, match="execution mode"):
        evidence.validate_parallel_release(
            output,
            tmp_path,
            full=True,
            require_acceptance=True,
            require_acceptance_verified=False,
        )


def test_partition_rejects_missing_duplicate_wrong_order_and_lane(
    sample: tuple[
        Path,
        tuple[Shard, ...],
        tuple[Path, ...],
        Callable[[Path], None],
        Callable[[Path, Shard], None],
    ],
    tmp_path: Path,
) -> None:
    collection, shards, attempts, vc, vo = sample
    first, second = shards
    bad = (
        (first,),
        (first, Shard("duplicate", first.nodes, PARALLEL_SHARD), second),
        (Shard(first.name, tuple(reversed(first.nodes)), first.mode), second),
        (first, Shard(second.name, second.nodes, PARALLEL_SHARD)),
    )
    for plan in bad:
        with pytest.raises(ValueError):
            validate_and_merge(
                tmp_path,
                collection,
                plan,
                attempts,
                tmp_path / "out.xml",
                verify_collection=vc,
                verify_origin=vo,
            )
    assert not (tmp_path / "out.xml").exists()


def test_failed_guard_and_artifact_change_never_publish(
    sample: tuple[
        Path,
        tuple[Shard, ...],
        tuple[Path, ...],
        Callable[[Path], None],
        Callable[[Path, Shard], None],
    ],
    tmp_path: Path,
) -> None:
    collection, shards, attempts, vc, vo = sample
    output = tmp_path / "out.xml"

    def failed(_path: Path, _shard: Shard) -> None:
        raise ValueError("timeout or cleanup unconfirmed")

    with pytest.raises(ValueError, match="timeout"):
        validate_and_merge(
            tmp_path,
            collection,
            shards,
            attempts,
            output,
            verify_collection=vc,
            verify_origin=failed,
        )
    (attempts[0] / "all.phases.jsonl").write_text("{}\n")
    with pytest.raises(ValueError, match="changed"):
        validate_and_merge(
            tmp_path,
            collection,
            shards,
            attempts,
            output,
            verify_collection=vc,
            verify_origin=vo,
        )
    assert not output.exists()


@pytest.mark.parametrize(
    "mutation", ("phase", "manifest_order", "case_order", "selection")
)
def test_malformed_ordered_evidence_is_rejected_even_after_origin_callback(
    sample: tuple[
        Path,
        tuple[Shard, ...],
        tuple[Path, ...],
        Callable[[Path], None],
        Callable[[Path, Shard], None],
    ],
    tmp_path: Path,
    mutation: str,
) -> None:
    collection, shards, attempts, verify_collection, _ = sample
    child = attempts[0]
    if mutation == "phase":
        path = child / "all.phases.jsonl"
        lines = path.read_text().splitlines()
        del lines[2]
        path.write_text("\n".join(lines) + "\n")
    elif mutation == "selection":
        (child / "selection.json").write_text(
            json.dumps(tuple(reversed(shards[0].nodes)))
        )
    else:
        path = child / "all.xml"
        tree = ET.parse(path)
        suite = tree.find("testsuite")
        assert suite is not None
        if mutation == "manifest_order":
            manifest = suite.find(f"./properties/property[@name='{evidence.MANIFEST}']")
            assert manifest is not None
            manifest.set(
                "value", json.dumps([node for node, _ in reversed(shards[0].nodes)])
            )
        else:
            cases = suite.findall("testcase")
            for case in cases:
                suite.remove(case)
            suite.extend(reversed(cases))
        tree.write(path, encoding="utf-8")
    with pytest.raises(ValueError):
        validate_and_merge(
            tmp_path,
            collection,
            shards,
            attempts,
            tmp_path / "out.xml",
            verify_collection=verify_collection,
            # This isolates the completion validator from the real origin verifier.
            verify_origin=lambda _directory, _shard: None,
        )
    assert not (tmp_path / "out.xml").exists()
