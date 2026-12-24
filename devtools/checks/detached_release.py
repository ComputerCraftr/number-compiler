"""Submit and inspect one detached acceptance owner for a clean revision.

The detached process owns the normal release invocation and its EvidenceRun.
Loss of that process is reported as lost, never as accepted.
"""

from __future__ import annotations

import argparse
import io
import json
import os
import runpy
import stat
import subprocess
import sys
import time
from pathlib import Path
from typing import TextIO
from uuid import UUID, uuid4

from devtools.checks.durable_receipts import (
    AnchoredRun,
    ensure_private_run_store,
    require_private_store,
)
from devtools.checks.process_guard import process_snapshot
from devtools.checks.release_workers import MAX_WORKERS
from devtools.git_source import git_source
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping


class _BoundedLog(io.TextIOBase):
    def __init__(self, stream: TextIO) -> None:
        self.stream = stream
        self.remaining = 8 * 1024 * 1024

    def write(self, value: str) -> int:
        size = len(value.encode("utf-8"))
        if size > self.remaining:
            raise ValueError("detached log exceeded its byte limit")
        self.remaining -= size
        return self.stream.write(value)

    def flush(self) -> None:
        if not self.stream.closed:
            self.stream.flush()


def _job_name(value: str) -> str:
    if not value.startswith("detached-") or len(value) != 41:
        raise ValueError("invalid detached job identifier")
    if UUID(hex=value[9:]).hex != value[9:]:
        raise ValueError("invalid detached job identifier")
    return value


def _read(path: Path, repository: Path) -> dict[str, object]:
    parent = require_private_store(path.parent, repository)
    held = os.open(parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        visible = parent.lstat()
        info = os.fstat(held)
        if (visible.st_dev, visible.st_ino) != (info.st_dev, info.st_ino):
            raise ValueError("detached job directory changed")
        fd = os.open(
            path.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=held
        )
        try:
            info = os.fstat(fd)
            if (
                not stat.S_ISREG(info.st_mode)
                or info.st_uid != os.geteuid()
                or info.st_mode & 0o077
                or info.st_nlink != 1
                or info.st_size > 65536
            ):
                raise ValueError("detached job record is not private and bounded")
            with os.fdopen(fd, "rb", closefd=False) as stream:
                payload = stream.read(65537)
            after = os.fstat(fd)
            current = os.stat(path.name, dir_fd=held, follow_symlinks=False)
            if (
                len(payload) > 65536
                or (
                    info.st_dev,
                    info.st_ino,
                    info.st_size,
                    info.st_mtime_ns,
                    info.st_ctime_ns,
                )
                != (
                    after.st_dev,
                    after.st_ino,
                    after.st_size,
                    after.st_mtime_ns,
                    after.st_ctime_ns,
                )
                or (after.st_dev, after.st_ino) != (current.st_dev, current.st_ino)
            ):
                raise ValueError("detached job record changed during read")
        finally:
            os.close(fd)
        visible = parent.lstat()
        if (visible.st_dev, visible.st_ino) != (
            os.fstat(held).st_dev,
            os.fstat(held).st_ino,
        ):
            raise ValueError("detached job directory was replaced")
        if require_private_store(parent, repository) != parent:
            raise ValueError("detached job directory changed")
    finally:
        os.close(held)
    value = string_keyed_mapping(json.loads(payload))
    if value is None:
        raise ValueError("invalid detached job record")
    return dict(value)


def supervisor_environment() -> dict[str, str]:
    """Keep launch-specific IPC and shell state out of every real worker."""
    transient = {
        "CODEX_TOOL_CALL_ID",
        "CODEX_MCP_PARENT_PID",
        "CODEX_MCP_PARENT_BINDING",
        "BROWSER_USE_ACCESS_EXECUTOR_ID",
        "BROWSER_USE_ACCESS_PIPE_PATH",
        "BROWSER_USE_ACCESS_VERIFYING_IDENTITY",
        "CODEX_APP_TOOLS_PIPE_PATH",
        "SHLVL",
        "_",
        "OLDPWD",
    }
    return {
        **{k: v for k, v in os.environ.items() if k not in transient},
        "PYTHONDONTWRITEBYTECODE": "1",
    }


def submit(
    repository: Path,
    workers: int,
    timings: Path,
    lock: Path,
    reuse: tuple[Path, ...] = (),
    *,
    auto_reuse: bool = True,
) -> str:
    repository = repository.resolve(strict=True)
    source = git_source(repository)
    if source.dirty or not 1 <= workers <= MAX_WORKERS:
        raise ValueError(
            "detached release requires clean source and a valid worker count"
        )
    from devtools.checks.main_landing import landing_identity

    landing_identity(repository, source.commit)
    timings = timings.resolve(strict=True)
    lock = lock.resolve(strict=True)
    store = ensure_private_run_store(repository)
    name = "detached-" + uuid4().hex
    command = [
        sys.executable,
        "-B",
        "-m",
        "devtools.checks.release",
        "detached",
        "_run",
        "--job",
        name,
        "--revision",
        source.commit,
        "--workers",
        str(workers),
        "--timings",
        str(timings),
        "--lock",
        str(lock),
    ]
    from devtools.checks.shard_candidates import original_candidate

    for prior in reuse or (original_candidate(repository) if auto_reuse else ()):
        command.extend(("--reuse-python", str(prior.absolute())))
    child = subprocess.Popen(
        command,
        cwd=repository,
        start_new_session=True,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        env=supervisor_environment(),
    )
    deadline = time.monotonic() + 20
    while time.monotonic() < deadline:
        identity = store / name / "started.json"
        if identity.exists():
            row = _read(identity, repository)
            if row.get("pid") != child.pid or row.get("revision") != source.commit:
                raise ValueError("detached supervisor identity changed")
            return name
        if child.poll() is not None:
            raise RuntimeError("detached supervisor exited before registration")
        time.sleep(0.05)
    raise TimeoutError(
        "detached supervisor did not register; inspect process before retry"
    )


def supervise(
    repository: Path,
    name: str,
    revision: str,
    workers: int,
    timings: Path,
    lock: Path,
    reuse: tuple[Path, ...] = (),
) -> int:
    repository = repository.resolve(strict=True)
    source = git_source(repository)
    if source.dirty or source.commit != revision:
        raise ValueError("detached supervisor source changed")
    store = ensure_private_run_store(repository)
    owner = AnchoredRun(store / _job_name(name), repository)
    process = process_snapshot().get(os.getpid())
    if process is None:
        owner.close()
        raise RuntimeError("cannot identify detached supervisor")
    owner.write(
        "started.json",
        json.dumps(
            {
                "pid": process.pid,
                "start": process.start_time,
                "revision": revision,
                "tree": source.tree,
                "evidence": name + "-evidence",
            }
        ).encode(),
        replace=False,
    )
    fd = os.open(
        "output.log",
        os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
        0o600,
        dir_fd=owner.fd,
    )
    code = 1
    try:
        with os.fdopen(fd, "w", encoding="utf-8", buffering=1) as log:
            oldout, olderr, oldargv = sys.stdout, sys.stderr, sys.argv
            sys.stdout = sys.stderr = _BoundedLog(log)
            sys.argv = [
                "devtools.checks.release",
                "--suite",
                "python",
                "--acceptance",
                "--bounded-shards",
                "--workers",
                str(workers),
                "--timings",
                str(timings),
                "--landing-lock",
                str(lock),
                "--output-dir",
                str(store / (name + "-evidence")),
            ]
            for prior in reuse:
                sys.argv.extend(("--reuse-python", str(prior)))
            try:
                try:
                    runpy.run_module("devtools.checks.release", run_name="__main__")
                    code = 0
                except SystemExit as error:
                    code = error.code if isinstance(error.code, int) else 1
            finally:
                sys.stdout, sys.stderr, sys.argv = oldout, olderr, oldargv
            log.flush()
            os.fsync(log.fileno())
        owner.write(
            "finished.json",
            json.dumps({"revision": revision, "exit_code": code}).encode(),
            replace=False,
        )
    finally:
        owner.close()
    return code


def poll(repository: Path, name: str) -> dict[str, object]:
    store = ensure_private_run_store(repository.resolve(strict=True))
    job = store / _job_name(name)
    started = _read(job / "started.json", repository)
    terminal = job / "finished.json"
    pid = started.get("pid")
    if type(pid) is not int:
        raise ValueError("invalid detached PID")
    process = process_snapshot().get(pid)
    active = (
        process is not None
        and process.start_time == started.get("start")
        and not process.state.startswith("Z")
    )
    if terminal.exists():
        result = _read(terminal, repository)
        if (
            result.get("revision") != started.get("revision")
            or type(result.get("exit_code")) is not int
        ):
            raise ValueError("detached completion identity changed")
        return {
            "state": "finishing" if active else "process-finished",
            **started,
            **result,
        }
    return {"state": "running" if active else "lost", **started}


def main(arguments: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("submit", "poll", "_run"))
    parser.add_argument("--job")
    parser.add_argument("--revision")
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--timings", type=Path)
    parser.add_argument("--lock", type=Path)
    parser.add_argument("--reuse-python", action="append", type=Path, default=[])
    parser.add_argument("--no-reuse-python", action="store_true")
    args = parser.parse_args(arguments)
    if args.no_reuse_python and (args.reuse_python or args.action != "submit"):
        parser.error("--no-reuse-python requires submit without explicit receipts")
    repo = Path.cwd().resolve(strict=True)
    if args.action == "poll":
        if args.reuse_python:
            parser.error("--reuse-python is only available at submission")
        if args.job is None:
            parser.error("--job is required")
        print(json.dumps(poll(repo, args.job), sort_keys=True))
        return 0
    if args.timings is None or args.lock is None:
        parser.error("--timings and --lock are required")
    if args.action == "submit":
        print(
            submit(
                repo,
                args.workers,
                args.timings,
                args.lock,
                tuple(args.reuse_python),
                auto_reuse=not args.no_reuse_python,
            )
        )
        return 0
    if args.job is None or args.revision is None:
        parser.error("supervisor job and revision are required")
    return supervise(
        repo,
        args.job,
        args.revision,
        args.workers,
        args.timings,
        args.lock,
        tuple(args.reuse_python),
    )
