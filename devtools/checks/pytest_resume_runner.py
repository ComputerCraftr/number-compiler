"""Run or reuse individually authenticated bounded pytest attempts.

Only the installed acceptance owner can seal coverage for a bounded lane.
"""

from __future__ import annotations

import json
from collections.abc import Callable, Mapping
from pathlib import Path
from uuid import uuid4

from devtools.checks.pytest_plan import Shard, read_nodes
from devtools.checks.pytest_resume_execution import persist_turn_json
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


def run_bounded_attempts(
    context: OriginContext,
    *,
    environment: Mapping[str, str],
    weights: Mapping[str, int] | Callable[[set[str]], Mapping[str, int]],
    on_turn: Callable[[str], None] | None = None,
    prior_runs: tuple[Path, ...] = (),
) -> tuple[tuple[Shard, ...], tuple[Path, ...]]:
    """Resume only origin-verified artifacts from the same durable context.

    A directory without a valid origin is a refusal, including a timeout with
    no sealed retirement. Never assume it is safe to retry after a restart.
    """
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

    nodes = read_nodes(collection)
    measured = weights({name for name, _ in nodes}) if callable(weights) else weights
    payload = plan_payload(nodes, measured)
    plan = run / "plan.json"
    if plan.exists() or plan.is_symlink():
        planned = verify_plan_origin(context, collection, plan)
        if json.loads(plan.read_text(encoding="utf-8")) != payload:
            raise ValueError("resume weights differ from the authenticated plan")
    else:
        if context.durable:
            from devtools.checks.durable_receipts import write_durable_receipt

            encoded = (
                json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n"
            ).encode()
            write_durable_receipt(plan, encoded, context.repository)
        else:
            persist_turn_json(plan, payload)
        issue_plan_origin(context, collection, plan)
        planned = verify_plan_origin(context, collection, plan)

    attempts: list[Path] = []
    for shard in planned:
        attempt = run / f"{shard.name}-attempt"
        if attempt.exists() or attempt.is_symlink():
            verify_shard_origin(context, attempt, shard)
        else:
            from devtools.checks.shard_reuse_inputs import (
                resolve_reused_attempt,
                try_issue_reused_shard_origin,
            )

            existing_origin = run / "shard-origins" / f"reused-{shard.name}.json"
            reused = (
                resolve_reused_attempt(context, existing_origin, shard)
                if existing_origin.exists() or existing_origin.is_symlink()
                else None
            )
            for prior in () if reused is not None else prior_runs:
                issued = try_issue_reused_shard_origin(context, prior, shard)
                if issued is not None:
                    reused = resolve_reused_attempt(context, issued, shard)
                    break
            if reused is not None:
                attempts.append(reused)
                if on_turn is not None:
                    on_turn(shard.name)
                continue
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

    return planned, tuple(attempts)


def run_resumable_coverage(
    context: OriginContext,
    *,
    environment: Mapping[str, str],
    weights: Mapping[str, int] | Callable[[set[str]], Mapping[str, int]],
    on_turn: Callable[[str], None] | None = None,
) -> tuple[Path, CoverageReport]:
    """Produce a diagnostic report without issuing a release seal."""
    planned, attempts = run_bounded_attempts(
        context, environment=environment, weights=weights, on_turn=on_turn
    )
    run = context.run_root
    root = context.repository
    collection = run / "collection" / "nodes.json"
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
