"""Overlap read-only quality checks under one existing command envelope."""

from __future__ import annotations

import os
import sys
from collections.abc import Callable, Mapping
from dataclasses import asdict
from pathlib import Path
from typing import Any

from devtools.checks.pytest_plan import write_json
from devtools.checks.release_workers import (
    Job,
    WorkerPool,
    worker_limit,
    worker_scratch,
)
from devtools.runs import EvidenceRun

# Toolchain setup, Pyright's npm tree, mutable check caches, repository-policy
# publication and wheel installation remain in the ordered outer runner.
INDEPENDENT_QUALITY = frozenset(
    ("dependency-consistency", "ruff", "format", "docs", "proof-index")
)


def run_quality_workers(
    run: EvidenceRun,
    commands: tuple[tuple[str, tuple[str, ...]], ...],
    workers: int,
    execute: Callable[..., bool],
    *,
    acceptance: bool,
) -> bool:
    request = run.path / "quality-request.json"
    with worker_scratch(run.root) as scratch:
        write_json(
            request, {"workers": workers, "commands": commands, "scratch": scratch}
        )
        return execute(
            run,
            "quality-independent",
            (
                sys.executable,
                "-m",
                "devtools.checks.release",
                "--worker-plan",
                str(request),
            ),
            acceptance=acceptance,
            record_fields={
                "execution_mode": "parallel-quality",
                "checks": [name for name, _ in commands],
            },
        )


def run_quality_plan(request: Mapping[str, Any], directory: Path) -> int:
    pool = WorkerPool(Path(request["scratch"]))
    limit = worker_limit(int(request["workers"]))
    jobs: list[Job] = []
    for name, command in request["commands"]:
        if name not in INDEPENDENT_QUALITY:
            raise ValueError("quality worker is outside the read-only selection")
        environment = {**os.environ}
        # Ruff lint and formatter must not write their shared default cache.
        environment["RUFF_CACHE_DIR"] = str(directory / name / "ruff-cache")
        jobs.append(Job(directory / name, tuple(command), environment))
    results = pool.run(jobs, limit)
    write_json(directory / "outcomes.json", [asdict(result) for result in results])
    return int(any(result.returncode for result in results))
