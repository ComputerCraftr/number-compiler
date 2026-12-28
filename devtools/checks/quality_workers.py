"""Overlap read-only quality checks under one existing command envelope."""

from __future__ import annotations

import json
import os
import sys
from collections.abc import Callable, Mapping
from dataclasses import asdict
from pathlib import Path
from typing import Any

from devtools.checks.guard_output import verify_log_receipt
from devtools.checks.pytest_plan import write_json
from devtools.checks.release_workers import (
    Job,
    WorkerPool,
    worker_limit,
    worker_scratch,
)
from devtools.checks.test_run_evidence import file_sha256
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

# Toolchain setup, the bundled Pyright wheel, mutable check caches, repository-policy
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
        passed = execute(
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
        if not passed:
            return False
        outcomes_path = run.path / "quality-workers" / "outcomes.json"
        try:
            value: object = json.loads(outcomes_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            value = None
        rows: list[Mapping[str, object]] = []
        if is_object_list(value):
            for item in value:
                row = string_keyed_mapping(item)
                if row is None:
                    rows = []
                    break
                rows.append(row)
        expected = {name for name, _ in commands}
        row_names = tuple(row.get("name") for row in rows)
        valid = (
            len(rows) == len(expected)
            and all(type(name) is str for name in row_names)
            and set(row_names) == expected
            and all(
                type(row.get("returncode")) is int and row["returncode"] == 0
                for row in rows
            )
        )
        if valid:
            try:
                for row in rows:
                    verify_log_receipt(
                        run.path / "quality-workers" / str(row["name"]) / "stdout.log",
                        row,
                    )
            except (OSError, ValueError):
                valid = False
        run.record(
            {
                "name": "quality-worker-outcomes",
                "worker_log_schema": 1,
                "outcome": "validated" if passed and valid else "rejected",
                "checks": sorted(expected),
                "worker_count": workers,
                "request_sha256": file_sha256(request),
                "outcomes_sha256": (
                    file_sha256(outcomes_path) if outcomes_path.is_file() else None
                ),
            }
        )
        return passed and valid


def run_quality_plan(request: Mapping[str, Any], directory: Path) -> int:
    pool = WorkerPool(Path(request["scratch"]))
    limit = worker_limit(int(request["workers"]))
    jobs: list[Job] = []
    for name, command in request["commands"]:
        if name not in INDEPENDENT_QUALITY:
            raise ValueError("quality worker is outside the read-only selection")
        environment = {**os.environ}
        # Ruff lint and formatter must not write their shared default cache.
        environment["RUFF_CACHE_DIR"] = str(
            Path(request["scratch"]) / name / "ruff-cache"
        )
        jobs.append(Job(directory / name, tuple(command), environment))
    proof_jobs = tuple(job for job in jobs if job.directory.name == "proof-index")
    if len(proof_jobs) > 1:
        raise ValueError("duplicate proof-index quality job")
    results = pool.run(proof_jobs, 1) if proof_jobs else ()
    if not any(result.returncode for result in results):
        remaining = tuple(job for job in jobs if job.directory.name != "proof-index")
        for offset in range(0, len(remaining), limit):
            batch = pool.run(remaining[offset : offset + limit], limit)
            results += batch
            if any(result.returncode for result in batch):
                break
    write_json(directory / "outcomes.json", [asdict(result) for result in results])
    return int(any(result.returncode for result in results))
