"""Schedule bounded Isabelle turns. Only the release runner issues evidence."""

from __future__ import annotations

import fcntl
import hashlib
import json
import os
import stat
import subprocess
import time
from collections import deque
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass, replace
from pathlib import Path
from typing import TypeVar

from devtools.checks.guard_output import GuardResult, python_argv
from devtools.checks.isabelle_preflight import proof_build_command
from devtools.checks.isabelle_registry import select_proof_sessions
from devtools.checks.isabelle_syntax import (
    session_dependency_closure,
    session_parent_closure,
)
from devtools.checks.process_guard import GuardLockBusy, run_guarded
from devtools.checks.validation_policy import (
    ISABELLE_MEMORY_BYTES,
    ISABELLE_SESSION_SECONDS,
    PYTHON_MEMORY_BYTES,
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
    landing_slice: bool = False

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
            *python_argv("source"),
            "-m",
            "devtools.checks.release",
            "--suite",
            suite,
            "--acceptance",
            *(("--landing-cache",) if self.release or self.landing_slice else ()),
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
            return replace(
                job,
                roots=(s.name,),
                release=False,
                landing_slice=job.release or job.landing_slice,
            )
    raise ValueError("no ready heap")


class TurnTimedOut(TimeoutError):
    """A turn expired and its worker/cache retirement was verified."""


class TurnQuarantined(RuntimeError):
    """A turn cannot safely release the queue to another worker."""


def checked_receipt(
    result_outcome: str,
    cleanup_confirmed: bool,
    output: Path,
    quarantine: Path,
    *,
    extra_retired: Callable[[], bool] | None = None,
) -> None:
    """Classify before any timeout can be requeued."""
    try:
        external_retired = extra_retired is None or extra_retired()
        verified = cleanup_confirmed and external_retired
    except BaseException as error:
        quarantine.write_text(str(output))
        raise TurnQuarantined("retirement check failed") from error
    if not verified:
        quarantine.write_text(str(output))
        raise TurnQuarantined("unverified worker retirement")
    if result_outcome in {"timeout", "session_timeout", "test_timeout"}:
        raise TurnTimedOut(f"bounded turn expired: {result_outcome}")


def run_short_turn(
    argv: tuple[str, ...],
    cwd: Path,
    lock: Path,
    output: Path,
    *,
    slot: float = 900,
    external: bool = False,
    extra_retired: Callable[[], bool] | None = None,
    guard_lock: Path | None = None,
    before_launch: Callable[[], None] | None = None,
    expected_lock_identity: tuple[int, int] | None = None,
    completed_guard: Callable[[GuardResult], None] | None = None,
) -> int:
    """Bound a known local release gate; external VM jobs need separate fencing.

    The caller must limit argv to reviewed gates. This is not proof admission.
    An external worker needs a verified extra_retired callback before reuse.
    """
    if not argv or not 0 < slot <= 1200:
        raise ValueError("invalid short-turn command or duration")
    if external and extra_retired is None:
        raise ValueError("external worker needs a retirement fence")
    quarantine = lock.with_name(lock.name + ".quarantine")
    with lock.open("a+b") as lease:
        fcntl.flock(lease, fcntl.LOCK_EX)

        def lock_unchanged() -> bool:
            if expected_lock_identity is None:
                return True
            try:
                held, visible = os.fstat(lease.fileno()), lock.lstat()
                return not lock.is_symlink() and (
                    held.st_dev,
                    held.st_ino,
                ) == expected_lock_identity == (visible.st_dev, visible.st_ino)
            except OSError:
                return False

        if not lock_unchanged():
            raise ValueError("validation lease identity changed before launch")
        if quarantine.exists():
            raise TurnQuarantined("validation slot quarantined")
        if before_launch is not None:
            before_launch()
        try:
            result = run_guarded(
                argv,
                output=output,
                cwd=cwd,
                timeout=slot - min(5.0, slot / 4),
                memory_bytes=PYTHON_MEMORY_BYTES,
                lock_path=guard_lock,
            )
        except GuardLockBusy:
            # The lower guard did not start a worker; no retirement needed.
            raise
        except BaseException as error:
            quarantine.write_text(str(output))
            raise TurnQuarantined("short-turn retirement not confirmed") from error
        try:
            checked_receipt(
                result.outcome,
                result.cleanup_confirmed,
                output,
                quarantine,
                extra_retired=extra_retired,
            )
        finally:
            if not lock_unchanged():
                quarantine.write_text(str(output))
                raise TurnQuarantined("validation lease identity changed during turn")
        if result.outcome not in {"completed", "child_failed"}:
            raise RuntimeError(f"short turn failed: {result.outcome}")
        if result.outcome == "completed" and result.child_returncode == 0:
            if completed_guard is not None:
                completed_guard(result)
        return result.child_returncode


def settings_digest(job: Job) -> str:
    """Bind tool and cache settings, including newly created user overrides."""
    base = job.executable.resolve(strict=True).parents[1]
    files = [
        job.executable,
        job.cache / "owner.json",
        base / "etc/settings",
        base / "etc/options",
        base / "etc/components",
    ]
    for home in sorted((job.cache / "home/.isabelle").glob("*")):
        files.extend(
            home / "etc" / n
            for n in ("settings", "preferences", "components", "options")
        )
    h = hashlib.sha256()
    for path in files:
        if path.exists():
            h.update(os.fsencode(path.resolve()))
            h.update(hashlib.sha256(path.read_bytes()).digest())
    h.update(repr(proof_build_command(str(job.executable), job.roots)).encode())
    h.update(
        repr(
            sorted(
                (k, v)
                for k, v in os.environ.items()
                if k.startswith(("ISABELLE_", "ML_", "JAVA_"))
            )
        ).encode()
    )
    return h.hexdigest()


def serve(
    jobs: Iterable[T],
    execute: Callable[[T, int], str],
    *,
    retries: int = 1,
    max_turns: int = 256,
) -> Iterator[tuple[T, str]]:
    """Retry only clean timeouts at the tail. Bound total resumptions per job."""
    if retries < 0 or max_turns < 1:
        raise ValueError("invalid turn limits")
    queue = deque((j, 0, 0) for j in jobs)
    while queue:
        item, attempt, failures = queue.popleft()
        try:
            status = execute(item, attempt)
        except TurnTimedOut:
            failures += 1
            status = "timeout"
        if status == "prebuilt" or (status == "timeout" and failures <= retries):
            if attempt + 1 >= max_turns:
                status = "exhausted"
            else:
                queue.append((item, attempt + 1, failures))
        yield item, status


def turn_receipt_path(target: Job, probe: bool, output: Path) -> Path:
    """Admit the lane's own receipt location without broadening probe paths."""
    if target.release and not probe:
        from devtools.checks.durable_receipts import (
            durable_receipt_root,
            require_durable_receipt_root,
            require_private_store,
        )

        if not output.is_absolute() or output.is_symlink():
            raise ValueError("foreign receipt")
        store = require_private_store(durable_receipt_root(target.cwd), target.cwd)
        runs = require_private_store(store / "runs", target.cwd)
        candidate = require_durable_receipt_root(output, target.cwd)
        if candidate != output or candidate.parent != runs:
            raise ValueError("foreign receipt")
        info = candidate.lstat()
        if (
            not stat.S_ISDIR(info.st_mode)
            or info.st_uid != os.geteuid()
            or stat.S_IMODE(info.st_mode) != 0o700
        ):
            raise ValueError("release receipt must be an owned private directory")
        return candidate
    receipt = output.resolve(strict=True)
    if not receipt.is_relative_to((target.cwd / "results" / "runs").resolve()):
        raise ValueError("foreign receipt")
    return receipt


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
    settings = settings_digest(job)
    versions = set[str]()

    def verify() -> None:
        job.check()
        if tuple(map(identity, bound)) != stamp or settings_digest(job) != settings:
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
            except GuardLockBusy:
                raise
            except BaseException as error:
                quarantine.write_text(str(output))
                raise TurnQuarantined("proof/cache retirement not confirmed") from error
            checked_receipt(
                result.outcome, result.cleanup_confirmed, output, quarantine
            )
            target.check()
            if result.outcome != "completed" and not (
                probe
                and result.outcome == "child_failed"
                and result.child_returncode == 1
            ):
                raise RuntimeError(f"{label} failed: {result.outcome}")
            receipt = turn_receipt_path(
                target, probe, Path(output.read_text().splitlines()[-1])
            )
            manifest = json.loads((receipt / "manifest.json").read_text())
            if manifest["git_source_before"]["git_commit"] != target.revision:
                raise ValueError("wrong revision")
            version = (receipt / "isabelle-version.log").read_text().strip()
            versions.add(version)
            if not version or len(versions) != 1:
                raise ValueError("Isabelle version drift")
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
        if target != job:
            _, left = invoke(job, "verify", True)
            if not set(left) < set(stale) or set(left).intersection(target.roots):
                raise ValueError("prebuilt heap did not survive verification")
        outcome = "accepted" if target == job else "prebuilt"
        (logs / "turn.json").write_text(
            json.dumps(
                dict(
                    outcome=outcome,
                    receipt=str(receipt),
                    revision=job.revision,
                    settings=settings,
                    version=next(iter(versions)),
                    stale=stale,
                    roots=target.roots,
                    seconds=slot - 10 + time.monotonic() - end,
                )
            )
        )
        return outcome
