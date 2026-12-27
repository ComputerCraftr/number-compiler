"""Run private subprocesses inside the release runner's existing outer guard."""

from __future__ import annotations

import os
import selectors
import subprocess
import tempfile
import time
from collections.abc import Callable, Sequence, Sized
from contextlib import ExitStack
from dataclasses import dataclass
from pathlib import Path
from typing import BinaryIO

from devtools.checks.guard_output import finalize_log, python_child_environment
from devtools.checks.process_guard import MEMORY_BUDGET_ENV, guard_context_is_live
from devtools.checks.validation_policy import GIB

MAX_WORKERS = 12
_CONTROLLER_HEADROOM = GIB // 2
_WORKER_ALLOWANCE = 9 * GIB // 32
OUTPUT_LIMIT = 8 * 1024**2


def worker_scratch(root: Path) -> tempfile.TemporaryDirectory[str]:
    """Keep private test sources outside the checkout and its ignore rules."""
    parent = Path(tempfile.gettempdir()).resolve()
    if parent.is_relative_to(root.resolve()):
        parent = root.resolve().parent
    return tempfile.TemporaryDirectory(prefix="number-compiler-workers-", dir=parent)


def _linux_limits() -> tuple[int | None, int | None]:
    """Read effective cgroup v2 CPU and remaining memory limits when available."""
    try:
        relative = next(
            line.removeprefix("0::").lstrip("/")
            for line in Path("/proc/self/cgroup").read_text().splitlines()
            if line.startswith("0::")
        )
    except (OSError, StopIteration):
        return None, None
    base = Path("/sys/fs/cgroup")
    group = base / relative
    cpu, memory = None, None
    for path in (group, *group.parents):
        if not path.is_relative_to(base):
            break
        try:
            quota, period = (path / "cpu.max").read_text().split()
            if quota != "max":
                limit = max(1, int(quota) // int(period))
                cpu = limit if cpu is None else min(cpu, limit)
        except (OSError, ValueError, ZeroDivisionError):
            pass
        try:
            ceiling = (path / "memory.max").read_text().strip()
            if ceiling != "max":
                available = int(ceiling) - int((path / "memory.current").read_text())
                memory = available if memory is None else min(memory, available)
        except (OSError, ValueError):
            pass
    return cpu, memory


def worker_limit(requested: int) -> int:
    """Reserve planning headroom before applying the outer measured guard."""
    if not 1 <= requested <= MAX_WORKERS:
        raise ValueError(f"worker count must be between 1 and {MAX_WORKERS}")
    cpu = os.cpu_count() or 1
    affinity = getattr(os, "sched_getaffinity", None)
    if callable(affinity):
        assigned_cpus: object = affinity(0)
        if not isinstance(assigned_cpus, Sized):
            raise TypeError("CPU affinity must report its size")
        cpu = min(cpu, len(assigned_cpus))
    memory = int(os.environ[MEMORY_BUDGET_ENV])
    quota, remaining = _linux_limits()
    if quota is not None:
        cpu = min(cpu, quota)
    if remaining is not None:
        memory = min(memory, remaining)
    try:
        lines = Path("/proc/meminfo").read_text().splitlines()
        available = next(
            int(row.split()[1]) for row in lines if row.startswith("MemAvailable:")
        )
        memory = min(memory, available * 1024)
    except (OSError, StopIteration, ValueError, IndexError):
        pass
    return max(
        1, min(requested, cpu, (memory - _CONTROLLER_HEADROOM) // _WORKER_ALLOWANCE)
    )


@dataclass(frozen=True)
class Job:
    directory: Path
    command: tuple[str, ...]
    environment: dict[str, str]


@dataclass(frozen=True)
class JobResult:
    name: str
    returncode: int
    wall_seconds: float
    output_bytes: int | None = None
    log_sha256: str | None = None
    log_omitted: bool = False
    log_complete: bool = False


@dataclass(frozen=True)
class _Child:
    job: Job
    process: subprocess.Popen[bytes]
    log: BinaryIO
    started: float


class WorkerPool:
    """Drain private logs with a single output budget across all phases."""

    def __init__(self, scratch: Path) -> None:
        if not guard_context_is_live(os.environ):
            raise ValueError("worker plans require the release runner's live guard")
        if not scratch.is_dir() or scratch.resolve().is_relative_to(
            Path.cwd().resolve()
        ):
            raise ValueError("worker scratch must be outside the checkout")
        self.scratch = scratch
        self.output_bytes = 0

    def run(
        self,
        jobs: Sequence[Job],
        limit: int,
        *,
        on_result: Callable[[JobResult], None] | None = None,
    ) -> tuple[JobResult, ...]:
        if limit < 1 or len({job.directory.name for job in jobs}) != len(jobs):
            raise ValueError("worker group requires unique names and a positive limit")
        pending = iter(jobs)
        results: dict[str, JobResult] = {}
        children: dict[int, _Child] = {}
        with ExitStack() as stack, selectors.DefaultSelector() as output:

            def launch(job: Job) -> None:
                temporary = self.scratch / job.directory.name
                temporary.mkdir()
                job.directory.mkdir(parents=True, exist_ok=True)
                environment = python_child_environment(
                    {
                        **job.environment,
                        "TMPDIR": str(temporary),
                        "TEMP": str(temporary),
                        "TMP": str(temporary),
                    }
                )
                log = stack.enter_context((job.directory / "stdout.log").open("xb"))
                started = time.monotonic()
                process = subprocess.Popen(
                    job.command,
                    env=environment,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                )
                assert process.stdout is not None
                stack.callback(process.stdout.close)
                child = _Child(job, process, log, started)
                children[process.pid] = child
                output.register(process.stdout, selectors.EVENT_READ, process.pid)

            def refill() -> None:
                while len(children) < limit:
                    job = next(pending, None)
                    if job is None:
                        return
                    launch(job)

            try:
                refill()
                while children:
                    for key, _mask in output.select(0.05):
                        pid = int(key.data)
                        child = children[pid]
                        chunk = os.read(key.fd, 65536)
                        remaining = OUTPUT_LIMIT - self.output_bytes
                        child.log.write(chunk[:remaining])
                        child.log.flush()
                        self.output_bytes += len(chunk[:remaining])
                        if len(chunk) > remaining:
                            raise ValueError(
                                "worker logs exceeded the aggregate output limit"
                            )
                        if not chunk:
                            output.unregister(key.fd)
                    for pid, child in tuple(children.items()):
                        code = child.process.poll()
                        assert child.process.stdout is not None
                        if (
                            code is None
                            or child.process.stdout.fileno() in output.get_map()
                        ):
                            continue
                        name = child.job.directory.name
                        size = child.log.tell()
                        info = os.fstat(child.log.fileno())
                        child.log.close()
                        digest, omitted = finalize_log(
                            child.job.directory / "stdout.log",
                            (info.st_dev, info.st_ino),
                            size,
                            complete=True,
                        )
                        result = JobResult(
                            name,
                            code,
                            time.monotonic() - child.started,
                            size,
                            digest,
                            omitted,
                            True,
                        )
                        results[name] = result
                        if on_result is not None:
                            on_result(result)
                        print(
                            f"{name}: exit {code} ({result.wall_seconds:.2f}s)",
                            flush=True,
                        )
                        del children[pid]
                    refill()
            finally:
                for child in children.values():
                    if child.process.poll() is None:
                        child.process.terminate()
        return tuple(results[job.directory.name] for job in jobs)
