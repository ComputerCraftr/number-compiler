"""Real process lifetime controls for the detached acceptance owner."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from unittest.mock import patch

import pytest

from devtools.checks import detached_release
from devtools.git_source import git_source
from devtools.paths import repository_root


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
            subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-m",
                    "tests.repository.test_detached_release",
                    "submit",
                    owner,
                    revision,
                    str(seconds),
                ],
                check=True,
                timeout=10,
                cwd=repo,
            )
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
        run(lost, 1)
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            if detached_release.poll(repo, lost)["state"] == "lost":
                break
            time.sleep(0.05)
        else:
            raise AssertionError("dead owner still appeared alive")


if __name__ == "__main__":
    action, name, revision, delay = sys.argv[1:]
    if action == "submit":
        subprocess.Popen(
            [
                sys.executable,
                "-B",
                "-m",
                "tests.repository.test_detached_release",
                "owner",
                name,
                revision,
                delay,
            ],
            start_new_session=True,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
    elif action == "owner":

        def workload(*_args: object, **_kwargs: object) -> None:
            assert sys.argv[-4:] == [
                "--reuse-python",
                str(root / "old"),
                "--reuse-python",
                str(root / "new"),
            ]
            time.sleep(int(delay))
            if delay == "1":
                os._exit(17)

        root = repository_root().resolve()
        with patch("runpy.run_module", side_effect=workload):
            detached_release.supervise(
                root,
                name,
                revision,
                1,
                root,
                Path("/dev/null"),
                (root / "old", root / "new"),
            )
    else:
        raise ValueError("unknown test action")
