"""Collect, partition and run one authoritative pytest plan under a shared guard."""

from __future__ import annotations

import json
import os
import shutil
import sys
import tempfile
import time
import xml.etree.ElementTree as ET
from collections.abc import Callable, Mapping
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from devtools.checks.pytest_commands import pytest_command
from devtools.checks.pytest_partition import (
    COLLECTION_OPTION,
    SHARD_MODE_ENV,
    SHARD_OPTION,
    assignment_key,
)
from devtools.checks.pytest_policy import ACTIVE_TEST_ENV
from devtools.checks.pytest_weights import estimates, load_weights
from devtools.checks.release_workers import (
    MAX_WORKERS,
    Job,
    WorkerPool,
    worker_limit,
    worker_scratch,
)
from devtools.checks.test_run_evidence import (
    EXECUTION_MODE,
    MANIFEST,
    PLAN_FULL,
    PLAN_SELECTED,
    PROVENANCE_MODE_ENV,
    file_sha256,
    validate_parallel_release,
    validate_worker_junit,
)
from devtools.checks.validation_policy import ExecutionPolicy
from devtools.checks.worktree_evidence import dirty_source_digest
from devtools.git_source import git_source
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

PARALLEL_SHARD = "parallel-worker"
SERIAL_SHARD = "serial-plan-subset"
PARTITION_PLUGIN = "devtools.checks.pytest_partition"

CollectedNode = tuple[str, bool]


def write_json(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as output:
        json.dump(value, output, separators=(",", ":"))
        output.write("\n")


def read_nodes(path: Path) -> tuple[CollectedNode, ...]:
    payload: object = json.loads(path.read_text(encoding="utf-8"))
    if not is_object_list(payload) or not payload:
        raise ValueError("pytest plan requires a nonempty collection")
    nodes: list[CollectedNode] = []
    seen: set[str] = set()
    for row in payload:
        if not is_object_list(row) or len(row) != 2:
            raise ValueError("invalid collection node")
        node, serial = row
        if type(node) is not str or not node.startswith("tests/") or "::" not in node:
            raise ValueError("invalid collection node ID")
        if type(serial) is not bool or node in seen:
            raise ValueError("invalid lane or duplicate collection node ID")
        seen.add(node)
        nodes.append((node, serial))
    return tuple(nodes)


@dataclass(frozen=True)
class Shard:
    name: str
    nodes: tuple[CollectedNode, ...]
    mode: str


def partition_nodes(
    nodes: tuple[CollectedNode, ...],
    limit: int,
    weights: Mapping[str, int] | None = None,
) -> tuple[Shard, ...]:
    """Keep files together and retain the authoritative order within each lane."""
    if limit < 1:
        raise ValueError("pytest plan requires at least one worker")
    expected = estimates(tuple(node for node, _ in nodes), weights or {})
    files: dict[str, int] = {}
    for node, serial in nodes:
        if not serial:
            key = assignment_key(node)
            files[key] = files.get(key, 0) + expected[node]
    assignment: dict[str, int] = {}
    loads = [0] * min(limit, len(files))
    for file, count in sorted(files.items(), key=lambda pair: (-pair[1], pair[0])):
        worker = min(range(len(loads)), key=loads.__getitem__)
        loads[worker] += count
        assignment[file] = worker
    lanes: list[list[CollectedNode]] = [[] for _ in loads]
    serial_nodes: list[CollectedNode] = []
    for node, serial in nodes:
        row = (node, serial)
        if serial:
            serial_nodes.append(row)
        else:
            lanes[assignment[assignment_key(node)]].append(row)
    parallel = tuple(
        Shard(f"worker-{index + 1}", tuple(items), PARALLEL_SHARD)
        for index, items in enumerate(lanes)
    )
    if serial_nodes:
        return (*parallel, Shard("serial", tuple(serial_nodes), SERIAL_SHARD))
    return parallel


def _pytest_job(
    directory: Path,
    suite: str,
    selectors: tuple[str, ...],
    mark: str,
    environment: dict[str, str],
    *extra: str,
) -> Job:
    command = (
        *pytest_command(directory, suite, selectors, mark),
        "-p",
        PARTITION_PLUGIN,
        "-o",
        f"cache_dir={directory / 'pytest-cache'}",
        *extra,
    )
    return Job(directory, command, environment)


def validate_phases(path: Path, nodes: tuple[str, ...]) -> None:
    """Require one passing setup, call and teardown per planned node."""
    with path.open(encoding="utf-8") as stream:
        initial = string_keyed_mapping(json.loads(next(stream, "null")))
        if (
            initial is None
            or initial.get("phase") != "collection"
            or initial.get("selected_items") != len(nodes)
        ):
            raise ValueError(f"incomplete worker collection evidence in {path}")
        for node in nodes:
            for phase in ("setup", "call", "teardown"):
                row = string_keyed_mapping(json.loads(next(stream, "null")))
                if row is None or (
                    row.get("nodeid"),
                    row.get("phase"),
                    row.get("outcome"),
                ) != (node, phase, "passed"):
                    raise ValueError(
                        f"missing, repeated or unsuccessful {phase} for {node}"
                    )
        end = string_keyed_mapping(json.loads(next(stream, "null")))
        if (
            end is None
            or end.get("status") != "finished"
            or end.get("exitstatus") != 0
            or end.get("truncated") is not False
            or next(stream, "")
        ):
            raise ValueError(f"incomplete or extra worker phase evidence in {path}")


def _merge(
    junit: Path,
    directory: Path,
    suite: str,
    nodes: tuple[CollectedNode, ...],
    shards: tuple[Shard, ...],
    mode: str,
    started: float,
) -> None:
    cases: dict[str, ET.Element] = {}
    properties: ET.Element | None = None
    for shard in shards:
        child = directory / shard.name
        shard_xml = child / f"{suite}.xml"
        expected = tuple(node for node, _ in shard.nodes)
        worker_properties, results = validate_worker_junit(
            shard_xml,
            Path.cwd(),
            expected,
            execution_mode=shard.mode,
            provenance_mode=os.environ[PROVENANCE_MODE_ENV],
        )
        if cases.keys() & results.keys():
            raise ValueError(
                "worker results differ from their exact release partitions"
            )
        validate_phases(child / f"{suite}.phases.jsonl", expected)
        if properties is None:
            properties = worker_properties
        cases.update(results)
    if properties is None or set(cases) != {node for node, _ in nodes}:
        raise ValueError("parallel results do not cover the authoritative collection")
    for property_element in properties.findall("property"):
        name = property_element.get("name")
        if name == MANIFEST:
            property_element.set("value", json.dumps([node for node, _ in nodes]))
        elif name == EXECUTION_MODE:
            property_element.set("value", mode)
    root = ET.Element("testsuites")
    merged = ET.SubElement(
        root,
        "testsuite",
        name=suite,
        tests=str(len(nodes)),
        errors="0",
        failures="0",
        skipped="0",
        time=f"{time.monotonic() - started:.6f}",
    )
    merged.append(properties)
    merged.extend(cases[node] for node, _ in nodes)
    with junit.open("xb") as output:
        ET.ElementTree(root).write(output, encoding="utf-8", xml_declaration=True)


def shard_evidence(directory: Path, suite: str, shard: Shard) -> dict[str, object]:
    child = directory / shard.name
    return {
        "name": shard.name,
        "mode": shard.mode,
        "count": len(shard.nodes),
        "junit_sha256": file_sha256(child / f"{suite}.xml"),
        "phases_sha256": file_sha256(child / f"{suite}.phases.jsonl"),
    }


def run_plan(request: Mapping[str, Any], junit: Path) -> int:
    pool = WorkerPool(Path(request["scratch"]))
    started = time.monotonic()
    source = git_source(Path.cwd())
    if source.dirty and os.environ[PROVENANCE_MODE_ENV] == "acceptance":
        raise ValueError("an acceptance worker plan requires a clean source tree")
    dirty_digest = dirty_source_digest(Path.cwd(), source)
    suite = str(request["suite"])
    selectors = tuple(request["selectors"])
    mark = str(request["mark"])
    limit = worker_limit(int(request["workers"]))
    directory = junit.parent / f"{suite}-workers"
    collector = directory / "collection"
    authoritative = collector / "nodes.json"
    collect = _pytest_job(
        collector,
        suite,
        selectors,
        mark,
        dict(os.environ),
        "--collect-only",
        COLLECTION_OPTION,
        str(authoritative),
    )
    collection_result = pool.run((collect,), 1)
    write_json(directory / "collection-outcome.json", asdict(collection_result[0]))
    if collection_result[0].returncode:
        return 1
    nodes = read_nodes(authoritative)
    hints = tuple(Path(path) for path in request["timings"])
    weights, timing_sources = load_weights(
        junit.parent,
        {node for node, _ in nodes},
        hints,
        prefer_release=suite == "all" and selectors == ("tests",),
    )
    weight_file = directory / "weights.json"
    write_json(weight_file, dict(sorted(weights.items())))
    shards = partition_nodes(nodes, limit, weights)
    expected = estimates(tuple(node for node, _ in nodes), weights)
    write_json(
        directory / "schedule.json",
        {
            "workers": limit,
            "timing_sources": timing_sources,
            "shards": [
                {
                    "name": shard.name,
                    "count": len(shard.nodes),
                    "estimated_microseconds": sum(
                        expected[node] for node, _ in shard.nodes
                    )
                    if weights
                    else None,
                }
                for shard in shards
            ],
        },
    )
    jobs: list[Job] = []
    for shard in shards:
        child = directory / shard.name
        child.mkdir()
        selection = child / "selection.json"
        write_json(selection, shard.nodes)
        environment = {
            **os.environ,
            ACTIVE_TEST_ENV: str(child / "active-test"),
            SHARD_MODE_ENV: shard.mode,
        }
        files = tuple(dict.fromkeys(node.partition("::")[0] for node, _ in shard.nodes))
        jobs.append(
            _pytest_job(
                child, suite, files, mark, environment, SHARD_OPTION, str(selection)
            )
        )
    parallel_jobs = [job for job in jobs if job.directory.name != "serial"]
    serial_jobs = [job for job in jobs if job.directory.name == "serial"]
    parallel_started = time.monotonic()
    parallel_results = pool.run(parallel_jobs, limit)
    parallel_seconds = time.monotonic() - parallel_started
    write_json(
        directory / "parallel-outcome.json",
        {
            "wall_seconds": parallel_seconds,
            "workers": list(map(asdict, parallel_results)),
        },
    )
    if any(result.returncode for result in parallel_results):
        return 1
    serial_started = time.monotonic()
    serial_results = pool.run(serial_jobs, 1)
    serial_seconds = time.monotonic() - serial_started
    write_json(
        directory / "serial-outcome.json",
        {"wall_seconds": serial_seconds, "workers": list(map(asdict, serial_results))},
    )
    results = (*parallel_results, *serial_results)
    write_json(directory / "outcomes.json", [asdict(result) for result in results])
    if len(results) != len(shards) or any(result.returncode for result in results):
        return 1
    from devtools.checks.pytest_commands import RELEASE_MARK

    full = suite == "all" and selectors == ("tests",) and mark == RELEASE_MARK
    mode = PLAN_FULL if full else PLAN_SELECTED
    _merge(junit, directory, suite, nodes, shards, mode, started)
    if (
        git_source(Path.cwd()) != source
        or dirty_source_digest(Path.cwd(), source) != dirty_digest
    ):
        raise ValueError("source revision changed while running the pytest plan")
    write_json(
        directory / "summary.json",
        {
            "execution_mode": mode,
            "source": source.as_dict(),
            "dirty_source_sha256": dirty_digest,
            "provenance_mode": os.environ[PROVENANCE_MODE_ENV],
            "selectors": selectors,
            "mark": mark,
            "workers": limit,
            "tests": len(nodes),
            "collection_sha256": file_sha256(authoritative),
            "junit_sha256": file_sha256(junit),
            "outcomes_sha256": file_sha256(directory / "outcomes.json"),
            "weights_sha256": file_sha256(weight_file),
            "timing_sources": timing_sources,
            "collection_seconds": collection_result[0].wall_seconds,
            "parallel_seconds": parallel_seconds,
            "serial_seconds": serial_seconds,
            "shards": [shard_evidence(directory, suite, shard) for shard in shards],
        },
    )
    return 0


def run_pytest_workers(
    run: EvidenceRun,
    suite: str,
    selectors: tuple[str, ...],
    mark: str,
    workers: int,
    policy: ExecutionPolicy,
    acceptance: bool,
    *,
    execute: Callable[..., bool],
    timings: tuple[Path, ...] = (),
) -> bool:
    artifact_root = (
        Path(tempfile.mkdtemp(prefix="number-compiler-plan-"))
        if run.durable
        else run.path
    )
    junit = artifact_root / f"{suite}.xml"
    request = artifact_root / f"{suite}-request.json"
    root = artifact_root / f"{suite}-workers"
    names = tuple(f"worker-{index + 1}" for index in range(MAX_WORKERS)) + ("serial",)
    with worker_scratch(run.root) as scratch:
        write_json(
            request,
            {
                "suite": suite,
                "selectors": selectors,
                "mark": mark,
                "workers": workers,
                "timings": [str(path.resolve()) for path in timings],
                "scratch": scratch,
            },
        )
        command = (
            sys.executable,
            "-m",
            "devtools.checks.release",
            "--worker-plan",
            str(request),
            f"--junitxml={junit}",
        )
        if not execute(
            run,
            suite,
            command,
            policy,
            acceptance=acceptance,
            worker_active_paths=tuple(root / name / "active-test" for name in names),
        ):
            return False
    snapshot: Path | None = None
    try:
        inventory: dict[str, str] = {}
        if run.durable:
            from devtools.checks.artifact_promotion import snapshot_tree

            snapshot = Path(tempfile.mkdtemp(prefix="number-compiler-plan-validated-"))
            inventory = snapshot_tree(artifact_root, snapshot)
            checked_junit = snapshot / f"{suite}.xml"
        else:
            checked_junit = junit
        report = validate_parallel_release(
            checked_junit,
            run.root,
            full=suite == "all",
            require_acceptance=acceptance,
            require_acceptance_verified=False,
        )
        if snapshot is not None:
            rows = run.manifest.get("steps")
            if not isinstance(rows, list):
                raise ValueError("missing worker guard inventory")
            guards = [
                row
                for row in rows
                if isinstance(row, dict) and row.get("name") == suite
            ]
            if len(guards) != 1 or guards[0].get("command") != list(command):
                raise ValueError("worker command does not match its guard")
            promotion = run.promote_tree(snapshot, inventory, guards[0])
            durable_report = validate_parallel_release(
                run.path / f"{suite}.xml",
                run.root,
                full=suite == "all",
                require_acceptance=acceptance,
                require_acceptance_verified=False,
            )
            if durable_report != report:
                raise ValueError(
                    "promoted worker evidence differs from validated snapshot"
                )
            run.record(
                {
                    "name": f"{suite}-promotion",
                    "outcome": "verified",
                    "scratch_root": str(artifact_root),
                    **promotion,
                }
            )
            shutil.rmtree(artifact_root)
            shutil.rmtree(snapshot)
        run.record(
            {"name": f"{suite}-evidence", "outcome": "validated", "detail": report}
        )
    except (ValueError, OSError) as error:
        return reject_test_evidence(run, suite, error)
    return True


def reject_test_evidence(
    run: EvidenceRun, suite: str, error: ValueError | OSError
) -> bool:
    run.record(
        {"name": f"{suite}-evidence", "outcome": "rejected", "detail": str(error)}
    )
    print(f"{suite} evidence rejected: {error}", file=sys.stderr)
    return False
