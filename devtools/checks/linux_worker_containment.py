"""Own an Isabelle command's Linux descendants until the kernel has reaped them."""

from __future__ import annotations

import ctypes
import json
import os
import signal
import subprocess
import sys
import time
from collections.abc import Mapping
from pathlib import Path
from types import FrameType
from typing import BinaryIO, NamedTuple

_SET_PDEATHSIG = 1
_SET_CHILD_SUBREAPER = 36
_TERM_GRACE = 0.2
_REAP_LIMIT = 1.8
_POLL_INTERVAL = 0.01
WORKER_OPTION = "--internal-linux-reaper"
_BOOTSTRAP_ENV = "NUMBER_COMPILER_REAPER_BOOTSTRAP"
_PYTHON_PATH_ENV = ("PYTHONHOME", "PYTHONPATH")


class ContainedExit(NamedTuple):
    returncode: int
    retired_descendants: bool


def launch(
    command: tuple[str, ...], cwd: Path | None, environment: Mapping[str, str]
) -> tuple[subprocess.Popen[bytes], BinaryIO]:
    """Start a private subreaper and retain its private completion channel."""
    read_fd, write_fd = os.pipe()
    status = os.fdopen(read_fd, "rb")
    try:
        root = Path(__file__).resolve().parents[2]
        bootstrap = dict(environment)
        saved_paths = {
            key: bootstrap.pop(key) for key in _PYTHON_PATH_ENV if key in bootstrap
        }
        bootstrap["PYTHONPATH"] = os.pathsep.join(map(str, (root, root / "src")))
        bootstrap[_BOOTSTRAP_ENV] = json.dumps(
            {"paths": saved_paths, "cwd": str(cwd) if cwd is not None else None}
        )
        child = subprocess.Popen(
            (
                sys.executable,
                "-Ps",
                "-m",
                "devtools.checks.process_guard",
                WORKER_OPTION,
                str(write_fd),
                str(os.getpid()),
                *command,
            ),
            env=bootstrap,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            start_new_session=True,
            pass_fds=(write_fd,),
        )
    except BaseException:
        status.close()
        raise
    finally:
        os.close(write_fd)
    return child, status


def retire(child: subprocess.Popen[bytes], status: BinaryIO) -> ContainedExit:
    """Ask the subreaper to finish, then require confirmation from its private pipe."""
    if child.returncode is None:
        try:
            os.kill(child.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        child.wait(timeout=2)
    if child.returncode != 0:
        raise RuntimeError("Linux worker subreaper did not confirm cleanup")
    fd = status.fileno()
    os.set_blocking(fd, False)
    fields = os.read(fd, 64).split()
    if len(fields) != 2 or fields[1] not in (b"0", b"1"):
        raise RuntimeError("Linux worker subreaper did not confirm cleanup")
    try:
        return ContainedExit(int(fields[0]), fields[1] == b"1")
    except ValueError as error:
        raise RuntimeError(
            "Linux worker subreaper returned an invalid status"
        ) from error


def _prctl(option: int, value: int) -> None:
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(option, value, 0, 0, 0) != 0:
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))


def _drain_children(leader: subprocess.Popen[bytes]) -> bool:
    """Signal children and reap them, including new adoptees as parents exit."""
    started = time.monotonic()
    pid = os.getpid()
    children_file = Path(f"/proc/{pid}/task/{pid}/children")
    retired = False
    while True:
        try:
            waited, status = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            return retired
        if waited:
            if waited == leader.pid:
                leader.returncode = os.waitstatus_to_exitcode(status)
            continue
        retired = True
        elapsed = time.monotonic() - started
        if elapsed >= _REAP_LIMIT:
            raise RuntimeError("Linux worker subreaper still has live children")
        number = signal.SIGTERM if elapsed < _TERM_GRACE else signal.SIGKILL
        # Only this process can reap these direct children. Their PIDs remain
        # pinned from the kernel's child listing until the next waitpid above.
        for child in children_file.read_text(encoding="ascii").split():
            try:
                os.kill(int(child), number)
            except ProcessLookupError:
                pass
        time.sleep(_POLL_INTERVAL)


def worker_main(arguments: list[str]) -> None:
    """Run only inside the private worker mode of the guarded CLI."""
    status_fd, guard_pid = map(int, arguments[:2])
    command = arguments[2:]
    bootstrap = json.loads(os.environ.pop(_BOOTSTRAP_ENV))
    environment = dict(os.environ)
    for key in _PYTHON_PATH_ENV:
        environment.pop(key, None)
        if key in bootstrap["paths"]:
            environment[key] = bootstrap["paths"][key]
    cancelled = False

    def cancel(number: int, frame: FrameType | None) -> None:
        nonlocal cancelled
        cancelled = True

    signal.signal(signal.SIGTERM, cancel)
    os.set_inheritable(status_fd, False)
    _prctl(_SET_CHILD_SUBREAPER, 1)
    _prctl(_SET_PDEATHSIG, signal.SIGTERM)
    with os.fdopen(status_fd, "wb") as status:
        if cancelled or os.getppid() != guard_pid:
            status.write(b"-15 0\n")
            return
        try:
            leader = subprocess.Popen(command, cwd=bootstrap["cwd"], env=environment)
        except OSError as error:
            print(error, file=sys.stderr)
            status.write(b"127 0\n")
            return
        while not cancelled and leader.poll() is None:
            time.sleep(_POLL_INTERVAL)
        retired = _drain_children(leader)
        assert leader.returncode is not None
        status.write(f"{leader.returncode} {int(retired)}\n".encode("ascii"))
