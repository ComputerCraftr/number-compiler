"""Submit one source-pinned Isabelle turn to the shared host profile."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from pathlib import Path

from devtools.checks.guard_output import python_argv
from devtools.checks.process_guard import MEMORY_BUDGET_ENV
from devtools.checks.proof_turn import Job, run_turn, settings_digest
from devtools.checks.validation_policy import ISABELLE_MEMORY_BYTES, ISABELLE_THREADS
from verified_tooling.host_lease.scheduler import run_request


def _effective_memory() -> int:
    """Match the nested process guard's inherited positive memory cap."""
    inherited = os.environ.get(MEMORY_BUDGET_ENV)
    if inherited is None:
        return ISABELLE_MEMORY_BYTES
    try:
        memory = int(inherited)
    except ValueError as error:
        raise ValueError("inherited memory budget is invalid") from error
    if memory <= 0:
        raise ValueError("inherited memory budget must be positive")
    return min(memory, ISABELLE_MEMORY_BYTES)


def _bound_settings(job: Job, memory: int) -> str:
    """Include the enforced reservation in the queue's toolchain identity."""
    value = f"{settings_digest(job)}\0{memory}".encode()
    return hashlib.sha256(value).hexdigest()


def _check_supervisor_settings(
    job: Job, settings: str | None, memory: int | None
) -> None:
    if memory is None or memory != _effective_memory():
        raise ValueError("queued proof memory budget changed")
    if _bound_settings(job, memory) != settings:
        raise ValueError("queued proof settings changed")


def proof_request(
    job: Job,
    *,
    profile: Path,
    logs: Path,
    disk_bytes: int,
    wait_seconds: int,
    slot: int,
    resume_token: str | None = None,
) -> dict[str, object]:
    """Bind ticket identity to source and requested work, excluding scratch."""
    job.check()
    if job.cwd != Path.cwd() or job.release or job.landing_slice:
        raise ValueError("expected a selected local proof turn")
    if not 480 <= slot <= 1200 or disk_bytes <= 0:
        raise ValueError("invalid proof reservation")
    if not logs.is_absolute() or logs.exists() or logs.is_symlink():
        raise ValueError("require a new absolute receipt path")
    if not job.roots or len(set(job.roots)) != len(job.roots):
        raise ValueError("require distinct session names")
    features = sorted(job.roots)
    canonical = Job(job.cwd, job.revision, job.executable, job.cache, tuple(features))
    memory = _effective_memory()
    digest = _bound_settings(canonical, memory)
    request: dict[str, object] = {
        "schema": "verified-tooling-profile-job-v1",
        "profile": str(profile),
        "source": job.revision,
        "scope": "number-compiler:isabelle:proof-turn",
        "features": features,
        "toolchain": digest,
        "request": {
            "cpu_units": ISABELLE_THREADS,
            "memory_bytes": memory,
            "disk_bytes": disk_bytes,
            "resources": [
                f"cache:{job.cache.resolve(strict=True)}",
                f"target:{job.cwd}",
                f"target:{logs.resolve(strict=False)}",
            ],
            "wait_seconds": wait_seconds,
            "timeout_seconds": slot + 60,
        },
        "command": python_argv(
            "source",
            "-m",
            "devtools.maintenance.scheduled_proof",
            "--supervisor",
            str(os.getpid()),
            "--revision",
            job.revision,
            "--settings",
            digest,
            "--memory-bytes",
            str(memory),
            "--isabelle",
            str(job.executable),
            "--cache",
            str(job.cache),
            "--logs",
            str(logs),
            "--slot",
            str(slot),
            *features,
        ),
    }
    if resume_token is not None:
        request["resume_token"] = resume_token
    return request


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--isabelle", required=True, type=Path)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--logs", required=True, type=Path)
    parser.add_argument("--slot", default=480, type=int)
    parser.add_argument("--supervisor", type=int, help=argparse.SUPPRESS)
    parser.add_argument("--settings", help=argparse.SUPPRESS)
    parser.add_argument("--memory-bytes", type=int, help=argparse.SUPPRESS)
    parser.add_argument("--profile", type=Path)
    parser.add_argument("--disk-bytes", type=int)
    parser.add_argument("--wait-seconds", default=120, type=int)
    parser.add_argument("--resume-stdin", action="store_true")
    parser.add_argument("roots", nargs="+")
    options = parser.parse_args()
    job = Job(
        Path.cwd(),
        options.revision,
        options.isabelle,
        options.cache,
        tuple(options.roots),
    )
    if options.supervisor is not None:
        if options.supervisor != os.getppid() or os.getsid(0) != os.getpid():
            parser.error("expected a new session under the submitting scheduler")
        job.check()
        _check_supervisor_settings(job, options.settings, options.memory_bytes)
        # The host scheduler owns admission. Keep cache quarantine local and
        # distinct from the release runner's inner cache lock.
        turn = run_turn(
            job, job.cache / "proof-turn.lock", options.logs, slot=options.slot
        )
        print(turn, file=sys.stderr)
        return 0
    if options.profile is None or options.disk_bytes is None:
        parser.error("a shared host profile and disk reservation are required")
    request = proof_request(
        job,
        profile=options.profile,
        logs=options.logs,
        slot=options.slot,
        disk_bytes=options.disk_bytes,
        wait_seconds=options.wait_seconds,
        resume_token=sys.stdin.readline(66).strip() if options.resume_stdin else None,
    )
    result = run_request(request, stdout=sys.stderr.fileno())
    print(json.dumps(result))
    if result["status"] in {"requeue", "duplicate"}:
        return 75
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
