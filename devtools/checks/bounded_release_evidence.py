"""Seal completed bounded coverage while the authenticated runtime is live."""

from __future__ import annotations

import json
import tempfile
from collections.abc import Mapping
from dataclasses import asdict
from hashlib import sha256
from pathlib import Path

from devtools.checks.pytest_plan import Shard
from devtools.checks.pytest_shard_completion import validate_and_merge
from devtools.checks.pytest_shard_origin import (
    OriginContext,
    origin_context_digest,
    origin_path,
    verified_origin_batch,
)
from devtools.checks.release_lane_evidence import artifact_record, safe_relative_file
from devtools.checks.test_run_evidence import file_sha256
from devtools.checks.validation_policy import evidence_limits
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)


def publish_identical_seal_artifact(
    path: Path, payload: bytes, repository: Path
) -> None:
    """Create an artifact once or verify an identical previous publication."""
    from devtools.checks.artifact_promotion import verify_promoted_artifact
    from devtools.checks.durable_receipts import write_durable_receipt

    try:
        write_durable_receipt(path, payload, repository)
    except FileExistsError:
        verify_promoted_artifact(path.parent, path.name, sha256(payload).hexdigest())


def _source_paths(context: OriginContext, shards: tuple[Shard, ...]) -> list[Path]:
    root = context.run_root
    collection = root / "collection" / "nodes.json"
    paths = [
        collection,
        root / "plan.json",
        origin_path(context, collection.parent),
        root / "shard-origins" / "plan-plan.json.json",
    ]
    for shard in shards:
        attempt = root / f"{shard.name}-attempt"
        reused = root / "shard-origins" / f"reused-{shard.name}.json"
        if reused.exists() or reused.is_symlink():
            if attempt.exists() or attempt.is_symlink():
                raise ValueError("both local and reused shard origins exist")
            paths.append(reused)
            continue
        paths.extend(
            [
                origin_path(context, attempt),
                *(
                    attempt / name
                    for name in (
                        "guard.json",
                        "all.log",
                        "selection.json",
                        "all.xml",
                        "all.phases.jsonl",
                    )
                ),
            ]
        )
    paths.extend((collection.parent / "guard.json", collection.parent / "all.log"))
    inputs = root / "shard-inputs.json"
    if inputs.exists() or inputs.is_symlink():
        paths.append(inputs)
    return paths


def verify_bounded_coverage(context: OriginContext, output: Path) -> dict[str, object]:
    """Verify every shard and write a non-authorizing scratch coverage result."""
    if not context.durable:
        raise ValueError("bounded release requires a durable receipt context")
    root = context.run_root
    collection, plan = root / "collection" / "nodes.json", root / "plan.json"
    with verified_origin_batch(context) as checks:
        shards = checks.plan(collection, plan)
        from devtools.checks.shard_reuse_inputs import recorded_reuse_attempt
        from devtools.git_source import GitSource

        attempts = tuple(recorded_reuse_attempt(context, shard)[0] for shard in shards)

        def verify_attempt(path: Path, shard: Shard) -> GitSource | None:
            original = root / f"{shard.name}-attempt"
            if path == original:
                checks.shard(path, shard)
                return None
            result = recorded_reuse_attempt(context, shard)
            if result[0] != path:
                raise ValueError("historical shard attempt differs")
            return result[1]

        report = validate_and_merge(
            context.repository,
            collection,
            shards,
            attempts,
            output,
            verify_collection=checks.collection,
            verify_origin=verify_attempt,
        )
        for shard, attempt in zip(shards, attempts, strict=True):
            verify_attempt(attempt, shard)
        artifacts = [
            artifact_record(root.parent, path)
            for path in _source_paths(context, shards)
        ]
    return {
        "context": origin_context_digest(context),
        "report": asdict(report),
        "artifacts": artifacts,
    }


def publish_verified_coverage(
    context: OriginContext, verified: dict[str, object], payload: bytes
) -> dict[str, object]:
    """Recheck child output and publish it with the still-live original owner."""
    if not context.durable or context.durable_run is None or context.durable_run.closed:
        raise ValueError("a live durable owner is required")
    report = string_keyed_mapping(verified.get("report"))
    if report is None or set(report) != {
        "tests",
        "shards",
        "collection_sha256",
        "output_sha256",
    }:
        raise ValueError("invalid coverage report")
    for key in ("tests", "shards"):
        count = report[key]
        if type(count) is not int or count <= 0:
            raise ValueError("invalid coverage counts")
    if (
        verified.get("context") != origin_context_digest(context)
        or report.get("output_sha256") != sha256(payload).hexdigest()
    ):
        raise ValueError("verified coverage context or bytes changed")
    root, run = context.run_root, context.run_root.parent
    collection, plan = root / "collection" / "nodes.json", root / "plan.json"
    with verified_origin_batch(context) as checks:
        shards = checks.plan(collection, plan)
        expected = [
            artifact_record(run, path) for path in _source_paths(context, shards)
        ]
        from devtools.checks.shard_reuse_inputs import (
            verify_live_shard_inputs,
            verify_recorded_reuses,
        )

        verify_live_shard_inputs(context, shards)
        reuse_edges = verify_recorded_reuses(
            context, shards, _source_paths(context, shards)
        )
        if (
            len(shards) != report["shards"]
            or sum(len(shard.nodes) for shard in shards) != report["tests"]
            or expected != verified.get("artifacts")
            or report.get("collection_sha256") != file_sha256(collection)
        ):
            raise ValueError("verified coverage inputs changed")
    output = root / "release-verified-coverage.xml"
    publish_identical_seal_artifact(output, payload, context.repository)
    with verified_origin_batch(context) as checks:
        shards = checks.plan(collection, plan)
        verify_live_shard_inputs(context, shards)
        if [
            artifact_record(run, path) for path in _source_paths(context, shards)
        ] != expected or verify_recorded_reuses(
            context, shards, _source_paths(context, shards)
        ) != reuse_edges:
            raise ValueError("verified coverage inputs changed during publication")
    output_record = artifact_record(run, output)
    if output_record["sha256"] != report["output_sha256"]:
        raise ValueError("published coverage changed")
    artifacts = expected[:2] + [output_record] + expected[2:]
    seal = {
        "source": dict(context.source),
        "policy": dict(context.policy),
        "context": origin_context_digest(context),
        "wheels": {
            kind: row["sha256"]
            for kind, row in zip(("native", "pure"), context.wheels, strict=True)
        },
        "report": report,
        "shard_inputs_schema": 1 if (root / "shard-inputs.json").is_file() else None,
        "reuse_edges": reuse_edges,
        "artifacts": artifacts,
    }
    target = root / "release-seal.json"
    publish_identical_seal_artifact(
        target, json.dumps(seal, sort_keys=True).encode(), context.repository
    )
    return {
        "name": "bounded-shard-coverage",
        "outcome": "verified",
        "path": str(output.relative_to(run)),
        "seal": str(target.relative_to(run)),
        "seal_sha256": file_sha256(target),
        **report,
    }


def seal_bounded_release(context: OriginContext) -> dict[str, object]:
    """Verify and publish a complete bounded seal through the same owner."""
    from devtools.checks.shard_reuse_inputs import prepare_shard_inputs

    prepare_shard_inputs(context)
    with tempfile.TemporaryDirectory(prefix="number-compiler-seal-") as scratch:
        output = Path(scratch) / "coverage.xml"
        verified = verify_bounded_coverage(context, output)
        return publish_verified_coverage(context, verified, output.read_bytes())


def validate_bounded_release(
    run: Path,
    step: Mapping[str, object],
    source: Mapping[str, object],
    wheels: Mapping[str, object],
    *,
    repository: Path | None = None,
) -> tuple[dict[str, object], list[Path]]:
    report, paths, edges = _bounded_artifacts(run, step, source, wheels)
    if edges and repository is None:
        raise ValueError("historical reuse needs the owning repository")
    if edges and repository is not None:
        from devtools.checks.shard_reuse_inputs import validate_sealed_reuse_edges

        validate_sealed_reuse_edges(run, repository, source, edges, paths)
    return report, paths


def validate_original_coverage(
    run: Path,
    step: Mapping[str, object],
    source: Mapping[str, object],
    wheels: Mapping[str, object],
) -> None:
    """Only original, fully executed shards may supply historical results."""
    _, paths, edges = _bounded_artifacts(run, step, source, wheels)
    if edges or any(
        path.parent.name == "shard-origins" and path.name.startswith("reused-")
        for path in paths
    ):
        raise ValueError("transitive reuse is not supported")


def _bounded_artifacts(
    run: Path,
    step: Mapping[str, object],
    source: Mapping[str, object],
    wheels: Mapping[str, object],
) -> tuple[dict[str, object], list[Path], list[object]]:
    seal_path = safe_relative_file(run, step.get("seal"))
    if step.get("seal_sha256") != file_sha256(seal_path):
        raise ValueError("bounded seal changed")
    seal = string_keyed_mapping(json.loads(seal_path.read_text(encoding="utf-8")))
    if seal is None or seal.get("policy") != evidence_limits():
        raise ValueError("bounded policy changed")
    wheel_digests: dict[str, str] = {}
    for kind in ("native", "pure"):
        wheel = string_keyed_mapping(wheels.get(kind))
        wheel_sha = wheel.get("sha256") if wheel is not None else None
        if not isinstance(wheel_sha, str):
            raise ValueError("invalid bounded wheel")
        wheel_digests[kind] = wheel_sha
    if seal.get("source") != dict(source) or seal.get("wheels") != wheel_digests:
        raise ValueError("bounded coverage source or wheel changed")
    report = string_keyed_mapping(seal.get("report"))
    if report is None or any(step.get(key) != value for key, value in report.items()):
        raise ValueError("bounded coverage report changed")
    paths = [seal_path]
    artifacts = seal.get("artifacts")
    if not is_object_list(artifacts) or not artifacts:
        raise ValueError("missing bounded artifacts")
    for value in artifacts:
        entry = string_keyed_mapping(value)
        if entry is None:
            raise ValueError("invalid bounded artifact")
        path = safe_relative_file(run, entry.get("path"))
        if artifact_record(run, path) != entry:
            raise ValueError("bounded artifact changed")
        paths.append(path)
    edges: list[object] = []
    schema = seal.get("shard_inputs_schema")
    if schema not in (None, 1):
        raise ValueError("unsupported shard inputs schema")
    if schema == 1:
        from devtools.checks.shard_reuse_inputs import (
            validate_sealed_shard_inputs,
        )

        inputs = run / "bounded/shard-inputs.json"
        if inputs not in paths:
            raise ValueError("shard input record is not bound by the seal")
        validate_sealed_shard_inputs(inputs, run, source, wheel_digests)
        raw_edges = seal.get("reuse_edges", [])
        if not is_object_list(raw_edges):
            raise ValueError("invalid reuse edge inventory")
        edges = raw_edges
    elif seal.get("reuse_edges"):
        raise ValueError("reuse edges require input records")
    return dict(report), paths, edges


def _unit_gate(
    directory: Path,
    repository: Path,
    guard: Mapping[str, object],
    workers: int,
    suite: str,
    mark: str,
) -> tuple[set[str], list[Path], float]:
    """Validate the collection-inclusive source unit gate and its selection."""
    from devtools.checks.pytest_plan import read_nodes
    from devtools.checks.test_run_evidence import validate_parallel_release
    from devtools.checks.validation_policy import PYTHON_SUITE_SECONDS

    junit = directory / f"{suite}.xml"
    plan = directory / f"{suite}-workers"
    request = directory / f"{suite}-request.json"
    data = string_keyed_mapping(json.loads(request.read_bytes()))
    seconds = guard.get("elapsed_seconds")
    if (
        guard.get("outcome") != "completed"
        or guard.get("cleanup_confirmed") is not True
        or guard.get("timeout_seconds") != PYTHON_SUITE_SECONDS
        or isinstance(seconds, bool)
        or not isinstance(seconds, (float, int))
        or not 0 <= seconds < PYTHON_SUITE_SECONDS
        or data is None
        or data.get("suite") != suite
        or data.get("workers") != workers
        or data.get("selectors") != ["tests"]
        or data.get("mark") != mark
    ):
        raise ValueError("incomplete or narrowed source unit gate")
    report = validate_parallel_release(
        junit,
        repository,
        full=False,
        require_acceptance=True,
        require_acceptance_verified=True,
    )
    collection = plan / "collection/nodes.json"
    nodes = {name for name, _ in read_nodes(collection)}
    if (
        report.get("tests") != len(nodes)
        or report.get("mark") != mark
        or report.get("selectors") != ["tests"]
    ):
        raise ValueError("source unit collection disagrees with its result")
    paths = [
        junit,
        request,
        collection,
        *(
            plan / name
            for name in (
                "summary.json",
                "outcomes.json",
                "weights.json",
                "schedule.json",
                "collection-outcome.json",
                "parallel-outcome.json",
                "serial-outcome.json",
            )
        ),
    ]
    if report.get("worker_log_schema") == 1:
        from devtools.checks.guard_output import worker_log_artifacts

        paths.extend(
            path
            for path in worker_log_artifacts(plan, collection=True)
            if path not in paths
        )
    for selection in sorted(plan.glob("*/selection.json")):
        paths.extend(
            [
                selection,
                selection.parent / f"{suite}.xml",
                selection.parent / f"{suite}.phases.jsonl",
            ]
        )
    return nodes, paths, float(seconds)


def validate_source_unit(
    directory: Path, repository: Path, guard: Mapping[str, object], workers: int
) -> tuple[set[str], list[Path]]:
    from devtools.checks.pytest_commands import SOURCE_UNIT_MARK

    nodes, paths, _ = _unit_gate(
        directory, repository, guard, workers, "source-unit", SOURCE_UNIT_MARK
    )
    return nodes, paths


def check_unit_coverage(directory: Path, nodes: set[str]) -> Path:
    from devtools.checks.pytest_plan import read_nodes

    root = directory / "unit-workers/collection"
    installed = {node for node, _ in read_nodes(root / "nodes.json")}
    path = root / "requires-native.json"
    native: object = json.loads(path.read_bytes())
    if (
        not is_object_list(native)
        or not all(isinstance(item, str) for item in native)
        or len(set(native)) != len(native)
        or not set(native) <= installed
        or installed - set(native) != nodes
    ):
        raise ValueError(
            "installed units do not cover exactly source and native requirements"
        )
    return path


def validate_unit_partition(
    directory: Path,
    repository: Path,
    guard: Mapping[str, object],
    coverage: Mapping[str, object],
    workers: int,
) -> tuple[dict[str, object], list[Path]]:
    """Check the independently timed unit selection before adding validation."""
    from devtools.checks.pytest_commands import UNIT_MARK
    from devtools.checks.pytest_plan import read_nodes

    units, paths, seconds = _unit_gate(
        directory, repository, guard, workers, "unit", UNIT_MARK
    )
    validation = {
        name for name, _ in read_nodes(directory / "bounded/collection/nodes.json")
    }
    if units & validation or coverage.get("tests") != len(validation):
        raise ValueError("unit and validation partitions overlap or disagree")
    return {
        **coverage,
        "tests": len(units) + len(validation),
        "unit_seconds": seconds,
    }, paths
