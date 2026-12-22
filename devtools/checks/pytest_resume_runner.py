"""Run or reuse individually authenticated bounded pytest attempts.

This orchestrator emits diagnostic coverage only. It is not a release lane;
its results do not satisfy the ordinary full-suite aggregate guard.
"""

from __future__ import annotations

import json
import os
from collections.abc import Callable, Mapping
from pathlib import Path
from uuid import uuid4

from devtools.checks.pytest_plan import read_nodes
from devtools.checks.pytest_resume_plan import plan_payload
from devtools.checks.pytest_shard_completion import CoverageReport, validate_and_merge
from devtools.checks.pytest_shard_origin import (
    OriginContext,
    issue_plan_origin,
    run_collection_with_origin,
    run_shard_with_origin,
    verify_collection_origin,
    verify_plan_origin,
    verify_shard_origin,
)


def _save_plan(path: Path, payload: dict[str, object]) -> None:
    with path.open("x", encoding="utf-8") as stream:
        json.dump(payload, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def run_resumable_coverage(
    context: OriginContext,
    *,
    environment: Mapping[str, str],
    weights: Mapping[str, int],
    on_turn: Callable[[str], None] | None = None,
) -> tuple[Path, CoverageReport]:
    """Resume only origin-verified artifacts from the same durable context.

    A directory without a valid origin is a refusal, including a timeout with
    no sealed retirement. Never assume it is safe to retry after a restart.
    """
    root = context.repository
    run = context.run_root
    collection_attempt = run / "collection"
    collection = collection_attempt / "nodes.json"
    if collection_attempt.exists() or collection_attempt.is_symlink():
        verify_collection_origin(context, collection)
    else:
        run_collection_with_origin(context, collection_attempt, environment=environment)
        verify_collection_origin(context, collection)
        if on_turn is not None:
            on_turn("collection")
            verify_collection_origin(context, collection)

    payload = plan_payload(read_nodes(collection), weights)
    plan = run / "plan.json"
    if plan.exists() or plan.is_symlink():
        planned = verify_plan_origin(context, collection, plan)
        if json.loads(plan.read_text(encoding="utf-8")) != payload:
            raise ValueError("resume weights differ from the authenticated plan")
    else:
        _save_plan(plan, payload)
        issue_plan_origin(context, collection, plan)
        planned = verify_plan_origin(context, collection, plan)

    attempts: list[Path] = []
    for shard in planned:
        attempt = run / f"{shard.name}-attempt"
        if attempt.exists() or attempt.is_symlink():
            verify_shard_origin(context, attempt, shard)
        else:
            run_shard_with_origin(
                context,
                attempt,
                shard,
                environment=environment,
                collection=collection,
                plan=plan,
            )
            verify_shard_origin(context, attempt, shard)
            if on_turn is not None:
                on_turn(shard.name)
                verify_shard_origin(context, attempt, shard)
        attempts.append(attempt)

    output = run / f"bounded-coverage-{uuid4().hex}.xml"
    report = validate_and_merge(
        root,
        collection,
        planned,
        tuple(attempts),
        output,
        verify_collection=lambda path: verify_collection_origin(context, path),
        verify_origin=lambda path, shard: verify_shard_origin(context, path, shard),
    )
    return output, report
