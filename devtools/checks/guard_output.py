"""Bounded process output draining for the developer watchdog."""

from __future__ import annotations

import os
import time
from dataclasses import dataclass
from typing import BinaryIO, Protocol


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
