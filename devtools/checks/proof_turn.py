"""Schedule bounded Isabelle turns. Only the release runner issues evidence."""

from __future__ import annotations

import fcntl
import json
import os
import subprocess
import sys
import time
from collections import deque
from collections.abc import Iterable, Iterator
from dataclasses import dataclass, replace
from pathlib import Path
from typing import TypeVar

from devtools.checks.isabelle_registry import select_proof_sessions
from devtools.checks.isabelle_syntax import (
    session_dependency_closure,
    session_parent_closure,
)
from devtools.checks.process_guard import run_guarded
from devtools.checks.validation_policy import (
    ISABELLE_MEMORY_BYTES,
    ISABELLE_SESSION_SECONDS,
)

T = TypeVar("T")


def rotate(lanes: Iterable[Iterable[T]]) -> Iterator[T]:
    """Give each nonempty lane one process batch before serving it again."""
    ready = deque(iter(lane) for lane in lanes)
    while ready:
        lane = ready.popleft()
        try:
            item = next(lane)
        except StopIteration:
            continue
        ready.append(lane)
        yield item


@dataclass(frozen=True)
class Job:
    cwd: Path
    revision: str
    executable: Path
    cache: Path
    roots: tuple[str, ...] = ()
    release: bool = False

    def check(self) -> None:
        if self.release == bool(self.roots) or not self.cwd.is_absolute():
            raise ValueError("require explicit roots or the complete release")

        def git(*args: str) -> str:
            return subprocess.check_output(
                ("git", *args), cwd=self.cwd, text=True, timeout=10
            ).strip()

        if (
            Path(git("rev-parse", "--show-toplevel")).resolve()
            != self.cwd.resolve(strict=True)
            or git("rev-parse", "HEAD") != self.revision
            or git("status", "--porcelain", "--untracked-files=all")
        ):
            raise ValueError("stale or dirty validation checkout")

    def argv(self, *, probe: bool) -> tuple[str, ...]:
        suite = (
            "proof-preflight"
            if probe
            else ("proof-release" if self.release else "proofs")
        )
        return (
            sys.executable,
            "-m",
            "devtools.checks.release",
            "--suite",
            suite,
            "--acceptance",
            "--isabelle-cache",
            str(self.cache),
            "--isabelle",
            str(self.executable),
            *(arg for root in self.roots for arg in ("--session", root)),
        )

    def cold(self) -> tuple[tuple[str, ...], tuple[str, ...], tuple[str, ...]]:
        self.check()
        sessions, selected, _ = select_proof_sessions(
            self.cwd / "proofs" / "isabelle", self.roots
        )
        return (
            selected,
            session_parent_closure(sessions, selected),
            session_dependency_closure(sessions, selected),
        )


def identity(path: Path) -> tuple[Path, int, int]:
    info = path.stat()
    return path.resolve(strict=True), info.st_dev, info.st_ino


def frontier(job: Job, stale: tuple[str, ...]) -> Job:
    """Select one stale heap whose local parent chain is otherwise warm."""
    sessions, selected, _ = select_proof_sessions(
        job.cwd / "proofs" / "isabelle", job.roots
    )
    candidates = set(stale)
    parents = set(session_parent_closure(sessions, selected))
    if not candidates or not candidates <= parents:
        raise ValueError("unknown or external stale session")
    for s in sessions:
        if s.name in candidates and candidates.intersection(
            session_dependency_closure(sessions, (s.name,))
        ) == {s.name}:
            return replace(job, roots=(s.name,), release=False)
    raise ValueError("no ready heap")


def run_turn(job: Job, lock: Path, logs: Path, *, slot: int = 480) -> str:
    """Re-probe under the lease. A cold turn can build at most one heap."""
    if type(slot) is not int or not ISABELLE_SESSION_SECONDS + 90 <= slot <= 1200:
        raise ValueError("invalid turn budget")
    initial = job.cold()
    bound = (
        job.cwd,
        job.executable,
        job.cache,
        job.cache / "home",
        job.cache / "owner.json",
    )
    stamp = tuple(map(identity, bound))

    def verify() -> None:
        job.check()
        if tuple(map(identity, bound)) != stamp:
            raise ValueError("checkout, executable or cache replaced")
        if any(
            os.path.lexists(job.cache / item) for item in ("active.json", "worktree")
        ):
            raise RuntimeError("cache retirement unconfirmed")

    logs.mkdir(parents=True, exist_ok=False)
    quarantine = lock.with_name(lock.name + ".quarantine")
    with lock.open("a+b") as lease:
        fcntl.flock(lease, fcntl.LOCK_EX)
        end = time.monotonic() + slot - 10
        if quarantine.exists() or job.cold() != initial:
            raise RuntimeError("quarantined lease or changed proof graph")

        def invoke(
            target: Job, label: str, probe: bool
        ) -> tuple[Path, tuple[str, ...]]:
            verify()
            remaining = end - time.monotonic()
            if remaining < (15 if probe else ISABELLE_SESSION_SECONDS + 30):
                raise TimeoutError("insufficient remaining turn budget")
            output = logs / (label + ".log")
            try:
                result = run_guarded(
                    target.argv(probe=probe),
                    output=output,
                    cwd=target.cwd,
                    timeout=remaining,
                    memory_bytes=ISABELLE_MEMORY_BYTES,
                    environment={**os.environ, "PYTHONPATH": str(target.cwd / "src")},
                )
                verify()
                if not result.cleanup_confirmed:
                    raise RuntimeError("unverified process retirement")
            except BaseException:
                quarantine.write_text(str(output))
                raise
            target.check()
            if result.outcome != "completed" and not (
                probe
                and result.outcome == "child_failed"
                and result.child_returncode == 1
            ):
                raise RuntimeError(f"{label} failed: {result.outcome}")
            receipt = Path(output.read_text().splitlines()[-1]).resolve(strict=True)
            if not receipt.is_relative_to((target.cwd / "results" / "runs").resolve()):
                raise ValueError("foreign receipt")
            manifest = json.loads((receipt / "manifest.json").read_text())
            if manifest["git_source_before"]["git_commit"] != target.revision:
                raise ValueError("wrong revision")
            if not probe:
                if (
                    manifest["acceptance_verified"] is not True
                    or result.child_returncode != 0
                ):
                    raise ValueError("missing acceptance")
                return receipt, ()
            steps = {s["name"]: s for s in manifest["steps"]}
            fresh = steps["proof-cache-freshness"]
            roots, parents, imports = target.cold()
            for name, names in (("build", parents), ("import", imports)):
                inventory = steps[f"proof-session-{name}-inventory-parse"]
                if inventory["outcome"] != "accepted" or set(
                    inventory["required_project_sessions"]
                ) != set(names):
                    raise ValueError("inventory mismatch")
            stale = tuple(fresh["needs_build"])
            if (
                tuple(fresh["selected_root_sessions"]) != roots
                or not set(stale) <= set(parents)
                or fresh["outcome"] != ("needs_build" if stale else "up_to_date")
                or result.child_returncode != int(bool(stale))
            ):
                raise ValueError("incomplete freshness evidence")
            return receipt, stale

        _, stale = invoke(job, "inventory", True)
        target = job
        if stale and (len(stale) > 1 or job.release):
            target = frontier(job, stale)
            _, pending = invoke(target, "slice", True)
            if pending != target.roots:
                raise ValueError("slice freshness changed")
        receipt, _ = invoke(target, "acceptance", False)
        outcome = "accepted" if target == job else "prebuilt"
        (logs / "turn.json").write_text(
            json.dumps(
                dict(
                    outcome=outcome,
                    receipt=str(receipt),
                    revision=job.revision,
                    stale=stale,
                    roots=target.roots,
                    seconds=slot - 10 + time.monotonic() - end,
                )
            )
        )
        return outcome
