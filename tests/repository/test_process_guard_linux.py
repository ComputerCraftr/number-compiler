"""Linux procfs memory-read race regressions for the developer watchdog."""

from __future__ import annotations

import errno
import os
import sys
import time
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import cast

import pytest

from devtools.checks import process_guard


def _linux_memory_reader_for_status(
    monkeypatch: pytest.MonkeyPatch, status: str
) -> Callable[[int], int]:
    monkeypatch.setattr(sys, "platform", "linux")

    def read_status(_path: Path) -> str:
        return status

    monkeypatch.setattr(Path, "read_text", read_status)
    return process_guard.memory_reader()[1]


@pytest.mark.parametrize("state", ["Z (zombie)", "X (dead)", "x (dead)"])
def test_linux_memory_reader_treats_exited_process_without_rss_as_zero(
    monkeypatch: pytest.MonkeyPatch, state: str
) -> None:
    read_memory = _linux_memory_reader_for_status(
        monkeypatch, f"Name:\tworker\nState:\t{state}\nThreads:\t1\n"
    )

    assert read_memory(123) == 0


def test_linux_memory_reader_marks_missing_live_rss_as_retryable(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    read_memory = _linux_memory_reader_for_status(
        monkeypatch, "Name:\tworker\nState:\tS (sleeping)\nThreads:\t1\n"
    )

    with pytest.raises(OSError) as error:
        read_memory(123)

    assert error.value.errno == errno.EAGAIN


def test_linux_memory_reader_retries_missing_rss_during_child_startup(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(sys, "platform", "linux")
    statuses = iter(
        (
            "Name:\tworker\nState:\tR (running)\nThreads:\t1\n",
            "Name:\tworker\nState:\tS (sleeping)\nVmRSS:\t4 kB\n",
        )
    )
    sleeps: list[float] = []

    def read_status(path: Path) -> str:
        if path.name == "stat":
            return "123 (worker) R 1 123 123 0 0 0 " + "0 " * 13
        return next(statuses)

    monkeypatch.setattr(Path, "read_text", read_status)
    monkeypatch.setattr(time, "sleep", sleeps.append)

    read_memory = process_guard.memory_reader()[1]

    assert read_memory(123) == 4 * 1024
    assert sleeps == [
        cast(
            float, object.__getattribute__(process_guard, "_LINUX_STATUS_RETRY_SECONDS")
        )
    ]


@pytest.mark.parametrize("state", ["R (running)", "S (sleeping)"])
def test_linux_memory_reader_handles_exiting_task_without_address_space(
    monkeypatch: pytest.MonkeyPatch, state: str
) -> None:
    monkeypatch.setattr(sys, "platform", "linux")

    def read_status(path: Path) -> str:
        if path.name == "status":
            return f"Name:\tworker\nState:\t{state}\nThreads:\t1\n"
        # comm can include both spaces and parentheses.
        return "123 (odd ) task (name)) R 1 123 123 0 0 4194316 " + "0 " * 13

    monkeypatch.setattr(Path, "read_text", read_status)
    assert process_guard.memory_reader()[1](123) == 0


@pytest.mark.parametrize(
    "stat",
    [
        "123 (worker) R 1 123 123 0 0 0 " + "0 " * 13,
        "123 (worker) R 1 123 123 0 0 -1 " + "0 " * 13,
        "123 (worker) R 1 123 123 0 0 1099511627780 " + "0 " * 13,
        "124 (worker) R 1 123 123 0 0 4 " + "0 " * 13,
        "malformed",
        "123 (worker) R",
    ],
)
def test_linux_memory_reader_rejects_live_or_malformed_missing_rss(
    monkeypatch: pytest.MonkeyPatch, stat: str
) -> None:
    monkeypatch.setattr(sys, "platform", "linux")

    def no_sleep(_delay: float) -> None:
        pass

    monkeypatch.setattr(time, "sleep", no_sleep)

    def read_status(path: Path) -> str:
        return (
            "Name:\tworker\nState:\tR (running)\nThreads:\t1\n"
            if path.name == "status"
            else stat
        )

    monkeypatch.setattr(Path, "read_text", read_status)
    with pytest.raises(OSError) as error:
        process_guard.memory_reader()[1](123)
    assert error.value.errno == errno.EAGAIN


def test_linux_memory_reader_rejects_malformed_present_rss(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    read_memory = _linux_memory_reader_for_status(
        monkeypatch, "Name:\tworker\nState:\tR (running)\nVmRSS:\tinvalid kB\n"
    )
    with pytest.raises(ValueError):
        read_memory(123)


@pytest.mark.parametrize("state", ["Z (zombie)", "R (running)"])
def test_linux_memory_reader_rejects_exiting_multithreaded_leader(
    monkeypatch: pytest.MonkeyPatch, state: str
) -> None:
    read_memory = _linux_memory_reader_for_status(
        monkeypatch, f"Name:\tworker\nState:\t{state}\nThreads:\t2\n"
    )
    with pytest.raises(OSError) as error:
        read_memory(123)
    assert error.value.errno == errno.EAGAIN


def test_linux_snapshot_includes_authorized_zombie_leader(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(sys, "platform", "linux")
    root = process_guard.ProcessIdentity(123, 1, 123, "S", "original")
    zombie = process_guard.ProcessIdentity(123, 1, 123, "Z", "original")
    assert 123 in process_guard.snapshot_members(root, {}, {}, {123: zombie})


def test_transient_memory_read_race_rechecks_identity_and_fails_closed_for_live_process(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    member = process_guard.ProcessIdentity(123, 1, 123, "S", "original")
    snapshot_calls = 0
    read_calls = 0

    def snapshot() -> dict[int, process_guard.ProcessIdentity]:
        nonlocal snapshot_calls
        snapshot_calls += 1
        return {member.pid: member}

    def temporarily_unavailable(pid: int) -> int:
        nonlocal read_calls
        read_calls += 1
        raise OSError(errno.EAGAIN, "procfs status changed during read", pid)

    monkeypatch.setattr(process_guard, "process_snapshot", snapshot)

    with pytest.raises(OSError) as error:
        process_guard.read_member_footprint(member, temporarily_unavailable)

    assert error.value.errno == errno.EAGAIN
    assert snapshot_calls == 2
    assert read_calls == 2


def test_transient_memory_read_race_discards_exited_identity(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    member = process_guard.ProcessIdentity(123, 1, 123, "X", "original")

    def temporarily_unavailable(pid: int) -> int:
        raise OSError(errno.EAGAIN, "procfs status changed during read", pid)

    monkeypatch.setattr(process_guard, "process_snapshot", lambda: {member.pid: member})

    assert process_guard.read_member_footprint(member, temporarily_unavailable) == 0


# Procfs reader controls above use synthetic records on every host.
# The process containment cases below require the Linux kernel.
if sys.platform == "linux":

    @pytest.mark.validation
    @pytest.mark.parametrize(
        ("tail", "outcome", "returncode"),
        [("exit 0", "descendants_retired", 0), ("exec sleep 5", "timeout", -15)],
    )
    def test_isabelle_reaps_a_worker_orphaned_before_first_sample(
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        tail: str,
        outcome: str,
        returncode: int,
    ) -> None:
        executable = tmp_path / "isabelle"
        executable.write_text(
            "#!/bin/sh\n"
            '(setsid sh -c \'trap "" TERM; printf "%s\\n" "$$" > "$1"; exec sleep 5\' '
            'worker "$1" </dev/null >/dev/null 2>&1 &)\n'
            f"{tail}\n",
            encoding="utf-8",
        )
        executable.chmod(0o700)
        marker = tmp_path / "detached.pid"
        original_snapshot = process_guard.process_snapshot

        def delayed_first_snapshot() -> Mapping[int, process_guard.ProcessIdentity]:
            monkeypatch.setattr(process_guard, "process_snapshot", original_snapshot)
            deadline = time.monotonic() + 0.5
            while not marker.exists() and time.monotonic() < deadline:
                time.sleep(0.005)
            time.sleep(0.05)
            return original_snapshot()

        monkeypatch.setattr(process_guard, "process_snapshot", delayed_first_snapshot)
        result = process_guard.run_guarded(
            (str(executable), str(marker)),
            output=tmp_path / "worker.log",
            timeout=1,
            lock_path=tmp_path / "lock",
        )
        worker = int(marker.read_text(encoding="ascii"))
        assert result.outcome == outcome
        assert result.child_returncode == returncode
        assert result.cleanup_confirmed
        assert worker not in original_snapshot()

    @pytest.mark.validation
    def test_isabelle_containment_reports_the_command_status(tmp_path: Path) -> None:
        executable = tmp_path / "isabelle"
        executable.write_text(
            "#!/bin/sh\n"
            'test "$PWD" = "$1" && test "$PYTHONPATH" = original-import-path '
            '&& test "$PYTHONHOME" = original-python-home || exit 8\n'
            "exit 7\n",
            encoding="utf-8",
        )
        executable.chmod(0o700)
        environment = dict(os.environ)
        environment.update(
            PYTHONPATH="original-import-path", PYTHONHOME="original-python-home"
        )
        result = process_guard.run_guarded(
            (str(executable), str(tmp_path)),
            cwd=tmp_path,
            environment=environment,
            output=tmp_path / "worker.log",
            timeout=2,
            lock_path=tmp_path / "lock",
        )
        assert result.outcome == "child_failed"
        assert result.child_returncode == 7
        assert result.cleanup_confirmed


@pytest.mark.parametrize(
    "mutation",
    ["none", "live", "rss", "swap", "mapped", "foreign", "third", "missing", "changed"],
)
def test_linux_zombie_requires_detached_final_thread(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, mutation: str
) -> None:
    from devtools.checks.linux_memory import linux_memory_reader

    root = tmp_path / "123"
    for tid in ("123", "124"):
        task = root / "task" / tid
        task.mkdir(parents=True)
        state = "Z" if tid == "123" else "R"
        flags = 0 if tid == "124" and mutation == "live" else 4
        status = f"State: {state}\nTgid: 123\nPid: {tid}\nThreads: 2\n"
        if tid == "123":
            (root / "status").write_text(status)
        elif mutation == "foreign":
            status = status.replace("Tgid: 123", "Tgid: 999")
        elif mutation in ("rss", "swap"):
            status += "VmRSS: 5 kB\n" if mutation == "rss" else "VmSwap: 1 kB\n"
        (task / "status").write_text(status)
        (task / "stat").write_text(
            f"{tid} (java) {state} 1 1 1 0 0 {flags} " + "0 " * 13
        )
        (task / "statm").write_text("0 " * 7)
    peer = root / "task" / "124"
    if mutation == "mapped":
        (peer / "statm").write_text("1 0 0 0 0 0 0")
    elif mutation == "missing":
        (peer / "statm").unlink()
    elif mutation == "third":
        (root / "task" / "125").mkdir()
    elif mutation == "changed":
        (root / "task" / "123" / "status").write_text(
            "State: R\nTgid: 123\nPid: 123\nThreads: 2\n"
        )

    def proc_path(path: str) -> Path:
        return tmp_path / Path(path).relative_to("/proc")

    monkeypatch.setattr("devtools.checks.linux_memory.Path", proc_path)
    read = linux_memory_reader(1, 0)
    if mutation == "none":
        assert read(123) == 0
    else:
        with pytest.raises(OSError) as error:
            read(123)
        assert error.value.errno == errno.EAGAIN
