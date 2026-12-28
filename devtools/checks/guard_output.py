"""Bounded process output draining for the developer watchdog."""

from __future__ import annotations

import hashlib
import json
import os
import time
from collections.abc import Mapping
from dataclasses import dataclass, replace
from pathlib import Path
from typing import IO, BinaryIO, Protocol, cast

from verified_tooling.process.python_process import PythonMode as PythonMode
from verified_tooling.process.python_process import python_argv as python_argv
from verified_tooling.process.python_process import python_env as python_env

EMPTY_LOG_SHA256 = hashlib.sha256(b"").hexdigest()
PYTHON_ISOLATED_FLAGS = tuple(python_argv("isolated")[1:])
python_child_environment = python_env


class OutputObserver(Protocol):
    def observe_output(self, data: bytes, now: float) -> None: ...

    def finish_output(self, now: float) -> None: ...


class OutputSink:
    """Drain bounded pipe chunks; never write beyond the retained log cap."""

    def __init__(self, stream: BinaryIO, limit: int) -> None:
        self.stream = stream
        self.limit = limit
        self.observed = 0
        self.eof = False

    def drain(self, descriptor: int, observer: OutputObserver | None = None) -> bool:
        for _ in range(16):
            try:
                data = os.read(descriptor, min(65536, self.limit - self.observed + 1))
            except BlockingIOError:
                return False
            if not data:
                self.eof = True
                if observer is not None:
                    observer.finish_output(time.monotonic())
                return False
            remaining = self.limit - self.observed
            self.stream.write(data[:remaining])
            self.stream.flush()
            self.observed += len(data)
            if observer is not None:
                observer.observe_output(data, time.monotonic())
            if self.observed > self.limit:
                return True
        return False

    def finish(
        self,
        stream: IO[bytes] | None,
        cleanup_confirmed: bool,
        observer: OutputObserver | None,
        outcome: str,
    ) -> str:
        """Drain the last bytes after retirement, then close the pipe."""
        if stream is None:
            return outcome
        try:
            if (
                cleanup_confirmed
                and not self.eof
                and self.drain(stream.fileno(), observer)
            ):
                return "output_limit" if outcome == "completed" else outcome
            return outcome
        finally:
            stream.close()


@dataclass(frozen=True)
class GuardResult:
    schema: int
    outcome: str
    child_returncode: int
    elapsed_seconds: float
    sampled_peak_bytes: int | None
    memory_limit_bytes: int
    memory_measurement: str
    sample_interval_seconds: float
    samples: int
    output_bytes: int
    detail: str
    cleanup_confirmed: bool = True
    authenticated_isabelle_groups: int = 0
    log_complete: bool = False
    log_omitted: bool = False
    log_sha256: str | None = None


class GuardLockBusy(BlockingIOError):
    """The worker lock was unavailable before the guard launched a child."""

    def result(self, memory_bytes: int) -> GuardResult:
        return GuardResult(
            1,
            "guard_busy",
            -1,
            0.0,
            None,
            memory_bytes,
            "not_started",
            0.0,
            0,
            0,
            str(self),
            cleanup_confirmed=True,
        )


def finalize_log(
    path: Path, identity: tuple[int, int], size: int, *, complete: bool
) -> tuple[str, bool]:
    """Hash a closed owned log and omit it only after a complete empty stream."""
    import stat

    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        before = os.fstat(fd)
        if (
            not stat.S_ISREG(before.st_mode)
            or before.st_nlink != 1
            or before.st_uid != os.geteuid()
            or (before.st_dev, before.st_ino) != identity
            or before.st_size != size
        ):
            raise ValueError("guarded output changed before finalization")
        with os.fdopen(os.dup(fd), "rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        after = os.fstat(fd)
        visible = path.lstat()
        if (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns) != (
            before.st_dev,
            before.st_ino,
            before.st_size,
            before.st_mtime_ns,
        ) or (visible.st_dev, visible.st_ino) != identity:
            raise ValueError("guarded output changed during finalization")
    finally:
        os.close(fd)
    omitted = complete and size == 0
    if omitted:
        path.unlink()
    return digest, omitted


def finalize_guard(
    path: Path, result: GuardResult, identity: tuple[int, int]
) -> GuardResult:
    if result.log_complete and result.output_bytes == 0:
        digest, omitted = finalize_log(path, identity, 0, complete=True)
        return replace(result, log_sha256=digest, log_omitted=omitted)
    return result


def read_guard_text(path: Path, result: GuardResult) -> str:
    """Read retained output or verify the explicit complete-empty receipt."""
    if result.log_omitted:
        if (
            not result.log_complete
            or result.output_bytes != 0
            or result.log_sha256 != EMPTY_LOG_SHA256
            or path.exists()
            or path.is_symlink()
        ):
            raise ValueError("invalid empty guarded output receipt")
        return ""
    if path.is_symlink():
        raise ValueError("guarded output is linked")
    return path.read_text(errors="replace")


def verify_log_receipt(
    path: Path, record: Mapping[str, object], *, allow_legacy: bool = False
) -> None:
    """Check an observed complete stream or its explicit empty replacement."""
    if "log_complete" not in record:
        if allow_legacy and not path.is_symlink() and path.is_file():
            return
        raise ValueError("guarded worker log receipt is missing")
    size = record.get("output_bytes")
    digest = record.get("log_sha256")
    omitted = record.get("log_omitted")
    if (
        record.get("log_complete") is not True
        or type(size) is not int
        or not 0 <= size <= 8 * 1024**2
        or type(digest) is not str
        or type(omitted) is not bool
    ):
        raise ValueError("guarded worker log receipt is malformed")
    if omitted:
        if (
            size != 0
            or digest != EMPTY_LOG_SHA256
            or path.exists()
            or path.is_symlink()
        ):
            raise ValueError("guarded worker empty log receipt differs")
        return
    if path.is_symlink() or not path.is_file():
        raise ValueError("guarded worker log changed")
    info = path.lstat()
    actual, _omitted = finalize_log(
        path, (info.st_dev, info.st_ino), size, complete=False
    )
    if actual != digest:
        raise ValueError("guarded worker log changed")


def worker_log_artifacts(
    directory: Path, *, collection: bool = False
) -> tuple[Path, ...]:
    """Validate output records and return retained logs and the collection receipt."""
    records: object = json.loads((directory / "outcomes.json").read_text())
    if type(records) is not list:
        raise ValueError("worker log inventory is malformed")
    rows = list(cast(list[object], records))
    result: list[Path] = []
    if collection:
        row: object = json.loads((directory / "collection-outcome.json").read_text())
        if (
            type(row) is not dict
            or cast(dict[str, object], row).get("name") != "collection"
        ):
            raise ValueError("worker collection log receipt is missing")
        rows.append(cast(dict[str, object], row))
        result.append(directory / "collection-outcome.json")
    for raw in rows:
        if type(raw) is not dict:
            raise ValueError("worker log entry is malformed")
        entry = cast(dict[str, object], raw)
        name = entry.get("name")
        if type(name) is not str:
            raise ValueError("worker log entry is malformed")
        if not name or name in (".", "..") or Path(name).name != name:
            raise ValueError("worker log name is invalid")
        path = directory / name / "stdout.log"
        verify_log_receipt(path, entry)
        if entry["log_omitted"] is False:
            result.append(path)
    return tuple(result)
