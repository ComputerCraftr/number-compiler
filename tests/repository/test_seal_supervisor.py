"""Real OS failure controls for the live-owner seal supervisor."""

from __future__ import annotations

import os
import signal
import time
from pathlib import Path

import pytest

from devtools.checks.seal_supervisor import supervised_seal


def test_signal_killed_child_retries_once(tmp_path: Path) -> None:
    marker = tmp_path / "attempt"

    def action() -> dict[str, object]:
        if not marker.exists():
            marker.write_text(str(os.getpid()))
            os.kill(os.getpid(), signal.SIGKILL)
        return {"result": "verified"}

    retries: list[int] = []
    assert supervised_seal(action, timeout=10, on_retry=retries.append) == {
        "result": "verified"
    }
    assert retries == [-signal.SIGKILL]
    killed = int(marker.read_text())
    with pytest.raises(ProcessLookupError):
        os.kill(killed, 0)


def test_non_signal_failure_does_not_retry(tmp_path: Path) -> None:
    marker = tmp_path / "attempt"

    def action() -> dict[str, object]:
        with marker.open("a") as stream:
            stream.write("x")
        raise ValueError("deliberate failure")

    with pytest.raises(RuntimeError, match="seal child failed"):
        supervised_seal(action, timeout=10)
    assert marker.read_text() == "x"


def test_timeout_retires_child_before_return(tmp_path: Path) -> None:
    marker = tmp_path / "pid"

    def action() -> dict[str, object]:
        marker.write_text(str(os.getpid()))
        time.sleep(10)
        return {"unexpected": True}

    with pytest.raises(TimeoutError):
        supervised_seal(action, timeout=0.5)
    child = int(marker.read_text())
    with pytest.raises(ProcessLookupError):
        os.kill(child, 0)
