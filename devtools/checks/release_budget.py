"""One wall clock for source admission, including time spent waiting for turns."""

from __future__ import annotations

import fcntl
import math
import os
import time
from collections.abc import Generator, Mapping, Sequence
from contextlib import contextmanager
from contextvars import ContextVar
from pathlib import Path

from devtools.checks.process_guard import DEADLINE_ENV, remaining_deadline_seconds
from devtools.checks.validation_policy import PYTHON_SUITE_SECONDS

PRE_WHEEL_SECONDS = 720
_SCRATCH: ContextVar[tuple[Path, int, int] | None] = ContextVar(
    "release_scratch", default=None
)


def owned_scratch(value: str) -> bool:
    """Recognize only the private temporary root allocated by this runner."""
    token = _SCRATCH.get()
    if token is None or str(token[0]) != value:
        return False
    root, device, inode = token
    info = root.lstat()
    return (
        (info.st_dev, info.st_ino) == (device, inode)
        and root.resolve(strict=True) == root
        and info.st_uid == os.geteuid()
        and info.st_mode & 0o077 == 0
    )


def pre_wheel_receipt(start: float) -> dict[str, object]:
    """Record the observed elapsed time under the pre-wheel budget."""
    return {
        "name": "pre-wheel-budget",
        "outcome": "completed",
        "limit_seconds": PRE_WHEEL_SECONDS,
        "wall_seconds": time.monotonic() - start,
    }


@contextmanager
def wall_budget(start: float, seconds: int) -> Generator[None, None, None]:
    previous = os.environ.get(DEADLINE_ENV)
    deadline = start + seconds
    if not math.isfinite(start) or start > time.monotonic():
        raise ValueError("invalid release start")
    if previous is not None:
        inherited = float(previous)
        if not math.isfinite(inherited):
            raise ValueError("invalid inherited deadline")
        deadline = min(deadline, inherited)
    if time.monotonic() >= deadline:
        raise TimeoutError("release budget exhausted before admission")
    os.environ[DEADLINE_ENV] = str(deadline)
    try:
        yield
        if time.monotonic() >= deadline:
            raise TimeoutError("release wall budget exhausted")
    finally:
        if previous is None:
            os.environ.pop(DEADLINE_ENV, None)
        else:
            os.environ[DEADLINE_ENV] = previous


def verify_admission(steps: Sequence[Mapping[str, object]]) -> None:
    names = [item.get("name") for item in steps]
    required = (
        "quality-worker-outcomes",
        "policy",
        "pyright-bundled-verify",
        "mypy",
        "pyright-coverage",
        "source-unit",
        "source-unit-evidence",
        "source-admission",
        "native-quality-0",
        "native-quality-coverage",
        "pre-wheel-budget",
        "package",
    )
    if any(names.count(name) != 1 for name in required):
        raise ValueError("missing or repeated admission stage")
    order = [names.index(name) for name in required]
    if order != sorted(order):
        raise ValueError("invalid release admission order")
    for name, limit in (
        ("source-admission", PYTHON_SUITE_SECONDS),
        ("pre-wheel-budget", PRE_WHEEL_SECONDS),
    ):
        step = steps[names.index(name)]
        elapsed = step.get("wall_seconds")
        if (
            step.get("outcome") != "completed"
            or step.get("limit_seconds") != limit
            or type(elapsed) not in (int, float)
            or not isinstance(elapsed, (int, float))
            or not 0 <= elapsed < limit
        ):
            raise ValueError(f"invalid {name} deadline receipt")


@contextmanager
def landing_slot(path: Path) -> Generator[None, None, None]:
    """Acquire only after static checks, charging contention to the outer clock."""
    from devtools.checks.linux_release_smoke import lock_identity
    from devtools.git_source import PreserveAcceptanceCheckoutError

    expected = lock_identity(path)
    quarantine = path.with_name(path.name + ".quarantine")
    with path.open("r+b") as lease:
        while True:
            remaining = remaining_deadline_seconds()
            try:
                fcntl.flock(lease, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                time.sleep(min(0.1, remaining))
        held = os.fstat(lease.fileno())
        if (
            (held.st_dev, held.st_ino) != expected
            or lock_identity(path) != expected
            or quarantine.exists()
        ):
            raise ValueError("unsafe landing lease")
        try:
            yield
        except (PreserveAcceptanceCheckoutError, KeyboardInterrupt):
            with quarantine.open("x") as marker:
                marker.write("Verify descendant cleanup before resuming validation.\n")
            raise


@contextmanager
def release_scratch(repository: Path) -> Generator[None, None, None]:
    """Keep disposable launch files separate from both receipts and checkout."""
    import tempfile

    from devtools.checks.durable_receipts import ensure_private_run_store

    store = ensure_private_run_store(repository).parent
    previous = tempfile.tempdir
    old_tmp = os.environ.get("TMPDIR")
    scratch = Path(tempfile.mkdtemp(dir=store.parent, prefix="release-scratch-"))
    info = scratch.lstat()
    token = _SCRATCH.set((scratch, info.st_dev, info.st_ino))
    try:
        tempfile.tempdir = str(scratch)
        os.environ["TMPDIR"] = str(scratch)
        yield
    finally:
        _SCRATCH.reset(token)
        tempfile.tempdir = previous
        if old_tmp is None:
            os.environ.pop("TMPDIR", None)
        else:
            os.environ["TMPDIR"] = old_tmp
        if scratch.exists() and not any(scratch.iterdir()):
            scratch.rmdir()


@contextmanager
def retirement_clock() -> Generator[None, None, None]:
    """Allow only post-failure Git identity checks and checkout retirement."""
    previous = os.environ.get(DEADLINE_ENV)
    expired = previous is not None and float(previous) <= time.monotonic()
    if expired:
        os.environ[DEADLINE_ENV] = str(time.monotonic() + 10)
    try:
        yield
    finally:
        if expired and previous is not None:
            os.environ[DEADLINE_ENV] = previous
