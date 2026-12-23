"""Validate bounded shard coverage without issuing a release-lane receipt.

Collection and shard origins must be verified by the caller against its trusted
run context. A merged report here is not a 300-second full-suite acceptance.
"""

from __future__ import annotations

import copy
import json
import xml.etree.ElementTree as ET
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from devtools.checks.pytest_partition import assignment_key
from devtools.checks.pytest_plan import (
    PARALLEL_SHARD,
    SERIAL_SHARD,
    CollectedNode,
    Shard,
    read_nodes,
    validate_phases,
)
from devtools.checks.test_run_evidence import (
    EXECUTION_MODE,
    GIT_COMMIT_AFTER,
    GIT_COMMIT_BEFORE,
    GIT_DIRTY_AFTER,
    GIT_DIRTY_BEFORE,
    GIT_OBJECT_FORMAT_AFTER,
    GIT_OBJECT_FORMAT_BEFORE,
    GIT_TREE_AFTER,
    GIT_TREE_BEFORE,
    MANIFEST,
    file_sha256,
    validate_worker_junit,
)
from devtools.git_source import GitSource, git_source

COVERAGE_MODE = "bounded-shard-coverage"


@dataclass(frozen=True, slots=True)
class CoverageReport:
    tests: int
    shards: int
    collection_sha256: str
    output_sha256: str


def _check_partition(
    nodes: tuple[CollectedNode, ...], shards: tuple[Shard, ...]
) -> None:
    expected = dict(nodes)
    if not shards or len(expected) != len(nodes):
        raise ValueError("missing or duplicate authoritative nodes")
    seen: set[str] = set()
    names: set[str] = set()
    key_owner: dict[str, str] = {}
    for shard in shards:
        if (
            type(shard.name) is not str
            or not shard.name
            or "/" in shard.name
            or "\\" in shard.name
            or shard.name in {".", ".."}
            or shard.name in names
            or not shard.nodes
            or shard.mode not in (PARALLEL_SHARD, SERIAL_SHARD)
        ):
            raise ValueError("invalid or duplicate shard")
        names.add(shard.name)
        lane = shard.mode == SERIAL_SHARD
        local = {node for node, _ in shard.nodes}
        if len(local) != len(shard.nodes) or seen & local:
            raise ValueError("duplicate shard node")
        if any(
            expected.get(node) is not serial or serial != lane
            for node, serial in shard.nodes
        ):
            raise ValueError("shard contains a foreign node or wrong lane")
        if tuple(row for row in nodes if row[0] in local) != shard.nodes:
            raise ValueError("shard does not preserve authoritative node order")
        for node, _ in shard.nodes:
            key = assignment_key(node)
            if key_owner.setdefault(key, shard.name) != shard.name:
                raise ValueError("indivisible assignment key crosses shards")
        seen.update(local)
    if seen != expected.keys():
        raise ValueError("shards do not cover the authoritative collection")


def validate_and_merge(
    root: Path,
    collection: Path,
    shards: tuple[Shard, ...],
    attempts: tuple[Path, ...],
    output: Path,
    *,
    verify_collection: Callable[[Path], None],
    verify_origin: Callable[[Path, Shard], GitSource | None],
) -> CoverageReport:
    """Validate exact ordered results from separately authenticated attempts.

    Each verifier must be bound to the expected source, policy and run; a
    successful callback is a prerequisite, not proof supplied by this module.
    The output is deliberately not a full-release JUnit or a lane attestation.
    """
    verify_collection(collection)
    nodes = read_nodes(collection)
    collection_sha256 = file_sha256(collection)
    verify_collection(collection)
    _check_partition(nodes, shards)
    if len(attempts) != len(shards):
        raise ValueError("missing or extra shard attempts")
    resolved_attempts = tuple(path.resolve(strict=True) for path in attempts)
    if len(set(resolved_attempts)) != len(attempts):
        raise ValueError("duplicate shard attempt directory")
    resolved_output = output.resolve()
    if resolved_output == collection.resolve() or any(
        resolved_output.is_relative_to(path) for path in resolved_attempts
    ):
        raise ValueError("coverage output overlaps input evidence")
    cases: dict[str, ET.Element] = {}
    properties: ET.Element | None = None
    reused = False
    for shard, directory in zip(shards, attempts, strict=True):
        if directory.is_symlink() or not directory.is_dir():
            raise ValueError("invalid shard attempt directory")
        historical_source = verify_origin(directory, shard)
        reused |= historical_source is not None
        if read_nodes(directory / "selection.json") != shard.nodes:
            raise ValueError("shard selection differs from its plan")
        expected = tuple(node for node, _ in shard.nodes)
        worker_properties, results = validate_worker_junit(
            directory / "all.xml",
            root,
            expected,
            execution_mode=shard.mode,
            provenance_mode="acceptance",
            verified_source=historical_source,
        )
        raw_manifest = [
            p.get("value")
            for p in worker_properties.findall("property")
            if p.get("name") == MANIFEST
        ]
        if len(raw_manifest) != 1 or json.loads(raw_manifest[0] or "null") != list(
            expected
        ):
            raise ValueError("worker JUnit manifest is not in shard order")
        if tuple(results) != expected:
            raise ValueError("worker JUnit cases are not in shard order")
        validate_phases(directory / "all.phases.jsonl", expected)
        if cases.keys() & results.keys():
            raise ValueError("duplicate worker JUnit result")
        cases.update(results)
        if properties is None:
            properties = copy.deepcopy(worker_properties)
        verify_origin(directory, shard)
    if properties is None or set(cases) != {node for node, _ in nodes}:
        raise ValueError("worker results do not cover the authoritative collection")
    verify_collection(collection)
    if file_sha256(collection) != collection_sha256:
        raise ValueError("authoritative collection changed during validation")
    for shard, directory in zip(shards, attempts, strict=True):
        verify_origin(directory, shard)
    derived: dict[str, str] = {}
    if reused:
        live = git_source(root)
        derived = {
            GIT_COMMIT_BEFORE: live.commit,
            GIT_COMMIT_AFTER: live.commit,
            GIT_TREE_BEFORE: live.tree,
            GIT_TREE_AFTER: live.tree,
            GIT_OBJECT_FORMAT_BEFORE: live.object_format,
            GIT_OBJECT_FORMAT_AFTER: live.object_format,
            GIT_DIRTY_BEFORE: str(live.dirty).lower(),
            GIT_DIRTY_AFTER: str(live.dirty).lower(),
        }
    for prop in properties.findall("property"):
        if prop.get("name") in derived:
            prop.set("value", derived[str(prop.get("name"))])
        if prop.get("name") == MANIFEST:
            prop.set("value", json.dumps([node for node, _ in nodes]))
        elif prop.get("name") == EXECUTION_MODE:
            prop.set("value", COVERAGE_MODE)
    document = ET.Element("testsuites")
    suite = ET.SubElement(
        document,
        "testsuite",
        name="bounded-shard-coverage",
        tests=str(len(nodes)),
        errors="0",
        failures="0",
        skipped="0",
    )
    suite.append(properties)
    suite.extend(cases[node] for node, _ in nodes)
    with output.open("xb") as stream:
        ET.ElementTree(document).write(stream, encoding="utf-8", xml_declaration=True)
    return CoverageReport(
        len(nodes), len(shards), collection_sha256, file_sha256(output)
    )
