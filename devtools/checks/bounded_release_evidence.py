"""Seal completed bounded coverage while the authenticated runtime is live."""

from __future__ import annotations

import json
from collections.abc import Mapping
from dataclasses import asdict
from pathlib import Path

from devtools.checks.pytest_shard_completion import validate_and_merge
from devtools.checks.pytest_shard_origin import (
    OriginContext,
    check_origin_current,
    origin_context_digest,
    origin_path,
    verify_collection_origin,
    verify_plan_origin,
    verify_shard_origin,
)
from devtools.checks.release_lane_evidence import artifact_record, safe_relative_file
from devtools.checks.test_run_evidence import file_sha256
from devtools.checks.validation_policy import evidence_limits
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)


def seal_bounded_release(context: OriginContext) -> dict[str, object]:
    """Bind the already validated merge to every authenticated input."""
    if not context.durable:
        raise ValueError("bounded release requires a durable receipt context")
    from devtools.checks.durable_receipts import require_durable_receipt_root

    require_durable_receipt_root(context.run_root, context.repository)
    root = context.run_root
    run = root.parent
    collection = root / "collection" / "nodes.json"
    plan = root / "plan.json"
    verify_collection_origin(context, collection)
    shards = verify_plan_origin(context, collection, plan)
    checked_output = root / "release-verified-coverage.xml"
    report = validate_and_merge(
        context.repository,
        collection,
        shards,
        tuple(root / f"{shard.name}-attempt" for shard in shards),
        checked_output,
        verify_collection=lambda path: verify_collection_origin(context, path),
        verify_origin=lambda path, shard: verify_shard_origin(context, path, shard),
    )
    output = checked_output
    paths = [
        collection,
        plan,
        output,
        origin_path(context, collection.parent),
        root / "shard-origins" / "plan-plan.json.json",
    ]
    for shard in shards:
        attempt = root / f"{shard.name}-attempt"
        verify_shard_origin(context, attempt, shard)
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
    check_origin_current(context)
    seal = {
        "source": dict(context.source),
        "policy": dict(context.policy),
        "context": origin_context_digest(context),
        "wheels": {
            kind: row["sha256"]
            for kind, row in zip(("native", "pure"), context.wheels, strict=True)
        },
        "report": asdict(report),
        "artifacts": [artifact_record(run, p) for p in paths],
    }
    target = root / "release-seal.json"
    from devtools.checks.durable_receipts import write_durable_receipt

    write_durable_receipt(
        target, json.dumps(seal, sort_keys=True).encode(), context.repository
    )
    return {
        "name": "bounded-shard-coverage",
        "outcome": "verified",
        "path": str(output.relative_to(run)),
        "seal": str(target.relative_to(run)),
        "seal_sha256": file_sha256(target),
        **asdict(report),
    }


def validate_bounded_release(
    run: Path,
    step: Mapping[str, object],
    source: Mapping[str, object],
    wheels: Mapping[str, object],
) -> tuple[dict[str, object], list[Path]]:
    seal_path = safe_relative_file(run, step.get("seal"))
    if step.get("seal_sha256") != file_sha256(seal_path):
        raise ValueError("bounded seal changed")
    seal = string_keyed_mapping(json.loads(seal_path.read_text(encoding="utf-8")))
    if seal is None or seal.get("policy") != evidence_limits():
        raise ValueError("bounded policy changed")
    wheel_digests = {}
    for kind in ("native", "pure"):
        wheel = string_keyed_mapping(wheels.get(kind))
        if wheel is None or type(wheel.get("sha256")) is not str:
            raise ValueError("invalid bounded wheel")
        wheel_digests[kind] = wheel["sha256"]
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
    return dict(report), paths


def validate_source_unit(
    directory: Path,
    repository: Path,
    guard: Mapping[str, object],
    workers: int,
) -> tuple[set[str], list[Path]]:
    """Validate the collection-inclusive source unit gate and its selection."""
    from devtools.checks.pytest_commands import UNIT_MARK
    from devtools.checks.pytest_plan import read_nodes
    from devtools.checks.test_run_evidence import validate_parallel_release
    from devtools.checks.validation_policy import PYTHON_SUITE_SECONDS

    junit = directory / "source-unit.xml"
    plan = directory / "source-unit-workers"
    request = directory / "source-unit-request.json"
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
        or data.get("suite") != "source-unit"
        or data.get("workers") != workers
        or data.get("selectors") != ["tests"]
        or data.get("mark") != UNIT_MARK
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
        or report.get("mark") != UNIT_MARK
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
    for selection in sorted(plan.glob("*/selection.json")):
        paths.extend(
            [
                selection,
                selection.parent / "source-unit.xml",
                selection.parent / "source-unit.phases.jsonl",
            ]
        )
    return nodes, paths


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
    from devtools.checks.test_run_evidence import validate_parallel_release
    from devtools.checks.validation_policy import PYTHON_SUITE_SECONDS

    junit = directory / "unit.xml"
    plan = directory / "unit-workers"
    request = directory / "unit-request.json"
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
        or data.get("suite") != "unit"
        or data.get("workers") != workers
        or data.get("selectors") != ["tests"]
        or data.get("mark") != UNIT_MARK
    ):
        raise ValueError("incomplete or narrowed unit gate")
    unit = validate_parallel_release(
        junit,
        repository,
        full=False,
        require_acceptance=True,
        require_acceptance_verified=True,
    )
    unit_nodes = plan / "collection/nodes.json"
    units = {name for name, _ in read_nodes(unit_nodes)}
    validation = {
        name for name, _ in read_nodes(directory / "bounded/collection/nodes.json")
    }
    if (
        units & validation
        or unit.get("tests") != len(units)
        or coverage.get("tests") != len(validation)
        or unit.get("mark") != UNIT_MARK
        or unit.get("selectors") != ["tests"]
    ):
        raise ValueError("unit and validation partitions overlap or disagree")
    paths = [
        junit,
        request,
        unit_nodes,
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
    for selection in sorted(plan.glob("*/selection.json")):
        paths.extend(
            [
                selection,
                selection.parent / "unit.xml",
                selection.parent / "unit.phases.jsonl",
            ]
        )
    return {
        **coverage,
        "tests": len(units) + len(validation),
        "unit_seconds": seconds,
    }, paths
