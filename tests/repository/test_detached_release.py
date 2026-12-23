"""Real process lifetime controls for the detached acceptance owner."""

from __future__ import annotations

import os
import signal
import tempfile
import time
from pathlib import Path

import pytest

from devtools.checks import detached_release
from devtools.git_source import git_source
from devtools.runs import repository_root


def test_real_owner_survives_submitter_exit_and_lost_owner_is_not_success(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    repo = repository_root().resolve()
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="detached-", dir=parent) as name:
        monkeypatch.setenv("NUMBER_COMPILER_RECEIPT_ROOT", name)
        revision = git_source(repo).commit

        def run(owner: str, seconds: int) -> int:
            intermediate = os.fork()
            if intermediate == 0:
                child = os.fork()
                if child:
                    os._exit(0)
                os.setsid()
                detached_release.runpy.run_module = lambda *_args, **_kwargs: (
                    time.sleep(seconds)
                )
                try:
                    detached_release.supervise(
                        repo, owner, revision, 1, repo, Path("/dev/null")
                    )
                finally:
                    os._exit(0)
            os.waitpid(intermediate, 0)
            deadline = time.monotonic() + 10
            while time.monotonic() < deadline:
                try:
                    result = detached_release.poll(repo, owner)
                    if result["state"] == "running":
                        return int(str(result["pid"]))
                except (FileNotFoundError, ValueError):
                    pass
                time.sleep(0.05)
            raise AssertionError("owner did not register")

        active = "detached-" + "a" * 32
        run(active, 2)
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            if detached_release.poll(repo, active)["state"] == "process-finished":
                break
            time.sleep(0.05)
        else:
            raise AssertionError("owner did not finish")

        lost = "detached-" + "b" * 32
        pid = run(lost, 30)
        os.kill(pid, signal.SIGKILL)
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            if detached_release.poll(repo, lost)["state"] == "lost":
                break
            time.sleep(0.05)
        else:
            raise AssertionError("dead owner still appeared alive")
