"""Run a bounded seal child while the authenticated owner remains alive."""

from __future__ import annotations

import json
import os
import signal
import subprocess
import time
from collections.abc import Callable
from typing import Any

from devtools.checks.process_guard import (
    ProcessIdentity,
    authorized_descendants,
    process_snapshot,
    retire_process,
)
from devtools.git_source import PreserveAcceptanceCheckoutError


class _Child:
    def __init__(self, pid: int) -> None:
        self.pid = pid
        self.returncode: int | None = None

    def wait(self, timeout: float | None = None) -> int:
        deadline = time.monotonic() + (timeout if timeout is not None else 1e9)
        while self.returncode is None:
            pid, status = os.waitpid(self.pid, os.WNOHANG)
            if pid:
                self.returncode = os.waitstatus_to_exitcode(status)
                break
            if time.monotonic() >= deadline:
                raise subprocess.TimeoutExpired("seal child", timeout or 1e9)
            time.sleep(0.02)
        return self.returncode


def _one_attempt(
    action: Callable[[], dict[str, Any]], timeout: float
) -> tuple[int, dict[str, Any] | None]:
    deadline = time.monotonic() + timeout
    ready_read, ready_write = os.pipe()
    go_read, go_write = os.pipe()
    result_read, result_write = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(ready_read)
        os.close(go_write)
        os.close(result_read)
        try:
            os.setsid()
            os.write(ready_write, b"1")
            os.close(ready_write)
            if os.read(go_read, 1) != b"1":
                os._exit(1)
            os.close(go_read)
            payload = json.dumps(action(), sort_keys=True).encode()
            if len(payload) > 4096:
                os._exit(1)
            os.write(result_write, payload)
            os.close(result_write)
            os._exit(0)
        except BaseException:
            os._exit(1)
    os.close(ready_write)
    os.close(go_read)
    os.close(result_write)
    child = _Child(pid)
    tracked: dict[int, ProcessIdentity] = {}
    identity: ProcessIdentity | None = None
    retired = False
    try:
        # The child publishes readiness before it can spawn any descendants.
        import select

        if (
            not select.select([ready_read], [], [], min(timeout, 5))[0]
            or os.read(ready_read, 1) != b"1"
        ):
            raise TimeoutError("seal child did not establish a new session")
        identity = process_snapshot().get(pid)
        if identity is None or identity.pgid != pid:
            raise RuntimeError("seal child identity was not established")
        os.write(go_write, b"1")
        os.close(go_write)
        go_write = -1
        while True:
            snapshot = process_snapshot()
            for descendant in authorized_descendants(identity, tracked, snapshot):
                tracked[descendant.pid] = descendant
            result = os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
            if result is not None:
                break
            if time.monotonic() >= deadline:
                raise TimeoutError("seal child timed out")
            time.sleep(0.05)
        code = retire_process(child, tracked, identity)
        retired = True
        if code != 0:
            return code, None
        os.set_blocking(result_read, False)
        data = os.read(result_read, 4097)
        if len(data) > 4096:
            raise ValueError("oversized seal result")
        value = json.loads(data)
        if not isinstance(value, dict):
            raise ValueError("invalid seal result")
        return code, value
    except BaseException:
        if not retired:
            try:
                retire_process(child, tracked, identity)
            except (OSError, RuntimeError, subprocess.TimeoutExpired) as error:
                raise PreserveAcceptanceCheckoutError(
                    "seal child retirement is unconfirmed"
                ) from error
        raise
    finally:
        os.close(ready_read)
        os.close(result_read)
        if go_write >= 0:
            os.close(go_write)


def supervised_seal(
    action: Callable[[], dict[str, Any]],
    *,
    timeout: float = 1200,
    on_retry: Callable[[int], None] | None = None,
) -> dict[str, Any]:
    """Retry one signal-killed child while retaining the original live owner."""
    if not 0 < timeout <= 1200:
        raise ValueError("invalid seal timeout")
    deadline = time.monotonic() + timeout
    for attempt in range(2):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError("seal deadline expired")
        code, result = _one_attempt(action, remaining)
        if code == 0 and result is not None:
            return result
        if attempt or code >= 0 or -code not in (signal.SIGKILL, signal.SIGTERM):
            raise RuntimeError(f"seal child failed with exit {code}")
        if on_retry is not None:
            on_retry(code)
    raise AssertionError("unreachable")
