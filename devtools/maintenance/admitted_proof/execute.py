"""Run one already-admitted proof turn and its source-bound AFP checks."""

from __future__ import annotations

import math
import os
import time
from pathlib import Path

from devtools.checks import proof_turn
from devtools.checks.guard_output import python_argv
from devtools.checks.isabelle_cache import isabelle_cache
from devtools.checks.process_guard import run_guarded
from devtools.checks.validation_policy import (
    ISABELLE_MEMORY_BYTES,
    ISABELLE_SESSION_SECONDS,
)


def execute(job: proof_turn.Job, logs: Path, lint: Path, deadline: float) -> None:
    """Run the leased turn, then lint each accepted root before the deadline."""
    if not math.isfinite(deadline):
        raise ValueError("proof deadline must be finite")
    end = min(deadline, time.monotonic() + 680)
    roots, _, _ = job.cold()
    slot = min(680, int(end - time.monotonic()))
    if slot < ISABELLE_SESSION_SECONDS + 90:
        raise TimeoutError("insufficient remaining proof turn budget")
    # run_turn checks the cache identity and runs the release owner's cache
    # lease. It also writes the accepted/prebuilt source-bound turn receipt.
    previous_home = os.environ.get("USER_HOME")
    os.environ["USER_HOME"] = str(job.cache / "home")
    try:
        outcome = proof_turn.run_turn(
            job, job.cache / "proof-turn.lock", logs, slot=slot
        )
    finally:
        if previous_home is None:
            os.environ.pop("USER_HOME", None)
        else:
            os.environ["USER_HOME"] = previous_home
    if outcome == "prebuilt":
        return
    if outcome != "accepted":
        raise ValueError("unexpected proof turn outcome")
    for session in roots:
        remaining = end - time.monotonic()
        if remaining <= 0:
            raise TimeoutError("proof turn expired before AFP checks completed")
        job.check()
        # The cache owner validates the repository identity, exclusive lock,
        # private home and prior retirement before a linter reads warm heaps.
        with isabelle_cache(
            job.cwd, job.cache, landing=job.release or job.landing_slice
        ) as cache:
            env = {
                **os.environ,
                "USER_HOME": str(cache.home),
                "PYTHONPATH": str(job.cwd / "src"),
            }
            result = run_guarded(
                (
                    *python_argv("source"),
                    "-m",
                    "devtools.checks.isabelle_semantic_lint",
                    session,
                    "--isabelle",
                    str(job.executable),
                    "--output",
                    str(lint / session),
                    "--receipt",
                ),
                cwd=job.cwd,
                output=logs / f"lint-{session}.log",
                timeout=min(float(ISABELLE_SESSION_SECONDS), remaining),
                memory_bytes=ISABELLE_MEMORY_BYTES,
                environment=env,
            )
            if not result.cleanup_confirmed:
                raise proof_turn.TurnQuarantined("AFP worker retirement not confirmed")
            job.check()
            cache.retire()
            if result.outcome != "completed" or result.child_returncode != 0:
                raise RuntimeError(f"AFP check failed for {session}: {result.outcome}")
