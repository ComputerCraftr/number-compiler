import sys
import time
from pathlib import Path
from types import SimpleNamespace

import pytest

from devtools.checks import proof_turn
from devtools.checks.proof_turn import (
    TurnQuarantined,
    TurnTimedOut,
    checked_receipt,
    run_short_turn,
)

WORKER = str(Path(__file__).with_name("proof_turn_worker.py"))


def test_short_turn_rejects_replaced_lease_before_start(tmp_path: Path) -> None:
    lock = tmp_path / "lease"
    lock.touch()
    info = lock.stat()
    lock.rename(tmp_path / "old-lease")
    lock.touch()
    with pytest.raises(ValueError, match="before launch"):
        run_short_turn(
            ("unused",),
            tmp_path,
            lock,
            tmp_path / "log",
            expected_lock_identity=(info.st_dev, info.st_ino),
        )
    assert not (tmp_path / "log").exists()


def test_short_turn_quarantines_lease_replaced_during_timeout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    lock = tmp_path / "lease"
    lock.touch()
    info = lock.stat()

    def fake_guard(*_args: object, **_kwargs: object) -> SimpleNamespace:
        lock.rename(tmp_path / "old-lease")
        lock.touch()
        return SimpleNamespace(
            outcome="timeout", cleanup_confirmed=True, child_returncode=0
        )

    monkeypatch.setattr(proof_turn, "run_guarded", fake_guard)
    with pytest.raises(TurnQuarantined, match="identity changed"):
        run_short_turn(
            ("unused",),
            tmp_path,
            lock,
            tmp_path / "log",
            expected_lock_identity=(info.st_dev, info.st_ino),
        )
    assert (tmp_path / "lease.quarantine").is_file()


def test_clean_timeout_does_not_quarantine(tmp_path: Path) -> None:
    quarantine = tmp_path / "quarantine"
    with pytest.raises(TurnTimedOut):
        checked_receipt("timeout", True, tmp_path / "worker.log", quarantine)
    assert not quarantine.exists()


def test_unconfirmed_external_worker_blocks_further_turns(tmp_path: Path) -> None:
    lock = tmp_path / "lease"
    quarantine = tmp_path / "lease.quarantine"
    output = tmp_path / "worker.log"
    with pytest.raises(TurnQuarantined):
        checked_receipt(
            "timeout", True, output, quarantine, extra_retired=lambda: False
        )
    assert quarantine.read_text() == str(output)
    with pytest.raises(TurnQuarantined):
        run_short_turn(
            (sys.executable, WORKER, "99"),
            tmp_path,
            lock,
            tmp_path / "not-started.log",
            slot=1,
        )
    assert not (tmp_path / "not-started.log").exists()


def test_short_turn_timeout_returns_slot_and_later_failure_is_visible(
    tmp_path: Path,
) -> None:
    lock = tmp_path / "lease"
    start = time.monotonic()
    with pytest.raises(TurnTimedOut):
        run_short_turn(
            (sys.executable, WORKER, "wait"),
            tmp_path,
            lock,
            tmp_path / "long.log",
            slot=1,
            guard_lock=tmp_path / "private-worker-lock",
        )
    assert time.monotonic() - start < 3
    assert not (tmp_path / "lease.quarantine").exists()
    assert (
        run_short_turn(
            (sys.executable, WORKER, "7"),
            tmp_path,
            lock,
            tmp_path / "short.log",
            slot=1,
            guard_lock=tmp_path / "private-worker-lock",
        )
        == 7
    )


def test_external_gate_needs_fence_before_launch(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="retirement fence"):
        run_short_turn(
            (sys.executable, WORKER, "99"),
            tmp_path,
            tmp_path / "lease",
            tmp_path / "guest.log",
            external=True,
        )
    assert not (tmp_path / "lease").exists()


def test_interrupted_external_retirement_quarantines(tmp_path: Path) -> None:
    def interrupted() -> bool:
        raise KeyboardInterrupt()

    quarantine = tmp_path / "lease.quarantine"
    with pytest.raises(TurnQuarantined):
        checked_receipt(
            "completed",
            True,
            tmp_path / "worker.log",
            quarantine,
            extra_retired=interrupted,
        )
    assert quarantine.exists()
