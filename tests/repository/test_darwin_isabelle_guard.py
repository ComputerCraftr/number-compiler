"""Native ownership checks for Isabelle's local Darwin process groups."""

from __future__ import annotations

import os
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import cast
from unittest.mock import patch

import pytest

from devtools.checks import process_guard
from devtools.checks.darwin_isabelle_containment import DarwinIsabelleContainment
from devtools.checks.guard_output import OutputObserver, OutputSink, python_argv
from tests.support.private_attributes import private_test_attribute


@pytest.fixture
def fake_isabelle(tmp_path: Path) -> tuple[tuple[str, ...], dict[str, str]]:
    support = Path(__file__).resolve().parents[1] / "support"
    fixture = support / "darwin_isabelle_fixture.py"
    home = tmp_path / "isabelle-home"
    helper = home / "contrib" / "bash_process"
    helper.parent.mkdir(parents=True)
    shutil.copy2(fixture, helper)
    helper.chmod(0o700)
    executable = tmp_path / "isabelle"
    executable.symlink_to(fixture)
    environment = dict(
        os.environ,
        NC_FAKE_HOME=str(home),
        NC_FAKE_HELPER=str(helper),
        NC_FAKE_MARKER=str(tmp_path / "worker-pid"),
    )
    job = support.parents[1] / "verified_tooling" / "process" / "isabelle_job.py"
    return (
        str(executable),
        "env",
        str(executable),
        "build",
        *python_argv("isolated", str(job)),
    ), environment


def _live(pid: int) -> bool:
    record = process_guard.process_snapshot().get(pid)
    return record is not None and not record.state.startswith("Z")


_GUARD_CHILD = str(
    Path(__file__).resolve().parents[1] / "support/subprocess_probes/guard_child.py"
)


def test_registered_sequential_workers_preserve_output_and_release_anchors(
    tmp_path: Path,
    fake_isabelle: tuple[tuple[str, ...], dict[str, str]],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    command, environment = fake_isabelle
    long_tmp = tmp_path / ("isolated-worker-" * 8)
    long_tmp.mkdir()
    monkeypatch.setattr(tempfile, "tempdir", str(long_tmp))
    log = tmp_path / "workers.log"
    result = process_guard.run_guarded(
        command,
        output=log,
        timeout=10,
        interval=0.05,
        lock_path=tmp_path / "guard.lock",
        environment={
            **environment,
            "NC_FAKE_MODE": "sequential",
            "NC_FAKE_TIMING": "timing",
        },
    )
    assert result.outcome == "completed" and result.cleanup_confirmed
    assert result.authenticated_isabelle_groups == 3
    assert log.read_text().count("first output\nsecond output\n") == 3


def test_orphan_worker_is_pinned_before_observation(
    tmp_path: Path, fake_isabelle: tuple[tuple[str, ...], dict[str, str]]
) -> None:
    command, environment = fake_isabelle
    marker = Path(environment["NC_FAKE_MARKER"])
    original = OutputSink.drain
    delayed = False
    reparented = False

    def after_worker_started(
        self: OutputSink, descriptor: int, observer: OutputObserver | None = None
    ) -> bool:
        nonlocal delayed, reparented
        if not delayed:
            delayed = True
            until = time.monotonic() + 5
            while time.monotonic() < until:
                if marker.exists():
                    process = process_guard.process_snapshot().get(
                        int(marker.read_text())
                    )
                    if process is not None and process.ppid == 1:
                        reparented = True
                        break
                time.sleep(0.01)
        return original(self, descriptor, observer)

    with patch.object(OutputSink, "drain", after_worker_started):
        result = process_guard.run_guarded(
            command,
            output=tmp_path / "orphan.log",
            timeout=10,
            interval=0.05,
            lock_path=tmp_path / "guard.lock",
            environment={**environment, "NC_FAKE_MODE": "orphan"},
        )
    assert marker.exists() and reparented
    assert result.outcome == "descendants_retired" and result.cleanup_confirmed
    assert result.authenticated_isabelle_groups == 1
    assert not _live(int(marker.read_text()))


def test_registered_worker_timeout_retires_the_group(
    tmp_path: Path, fake_isabelle: tuple[tuple[str, ...], dict[str, str]]
) -> None:
    command, environment = fake_isabelle
    unrelated = subprocess.Popen(("sleep", "30"), start_new_session=True)
    try:
        result = process_guard.run_guarded(
            command,
            output=tmp_path / "timeout.log",
            timeout=3,
            lock_path=tmp_path / "guard.lock",
            environment={**environment, "NC_FAKE_MODE": "timeout"},
        )
        assert result.outcome == "timeout" and result.cleanup_confirmed
        assert result.authenticated_isabelle_groups == 1
        assert not _live(int(Path(environment["NC_FAKE_MARKER"]).read_text()))
        assert unrelated.poll() is None
    finally:
        unrelated.kill()
        unrelated.wait(timeout=2)


@pytest.mark.parametrize("failure_point", ["receipt", "registration", "verification"])
def test_disconnected_relay_requires_authenticated_and_verified_cleanup(
    tmp_path: Path,
    fake_isabelle: tuple[tuple[str, ...], dict[str, str]],
    monkeypatch: pytest.MonkeyPatch,
    failure_point: str,
) -> None:
    command, environment = fake_isabelle
    authenticated_groups: set[int] = set()
    admit = cast(
        Callable[[DarwinIsabelleContainment, socket.socket], bool],
        private_test_attribute(DarwinIsabelleContainment, "_admit"),
    )

    def disconnect_relay(
        owner: DarwinIsabelleContainment, channel: socket.socket
    ) -> bool:
        if channel.recv(1, socket.MSG_PEEK) == b"A":
            relay = next(iter(owner.launchers.values()))[1]
            if failure_point == "registration":
                relay.shutdown(socket.SHUT_RDWR)
                raise OSError("relay disconnected before anchor admission")

            sendall = socket.socket.sendall

            def fail_relay_reply(target: socket.socket, data: bytes) -> None:
                if target is relay:
                    relay.shutdown(socket.SHUT_RDWR)
                    raise OSError("relay disconnected after anchor admission")
                sendall(target, data)

            try:
                with monkeypatch.context() as reply_patch:
                    reply_patch.setattr(socket.socket, "sendall", fail_relay_reply)
                    return admit(owner, channel)
            finally:
                authenticated_groups.update(owner.groups)
        return admit(owner, channel)

    monkeypatch.setattr(DarwinIsabelleContainment, "_admit", disconnect_relay)
    if failure_point == "verification":
        terminate = DarwinIsabelleContainment.terminate

        def unavailable_snapshot() -> Mapping[int, object]:
            raise OSError("cleanup snapshot unavailable")

        def stop_without_snapshot(
            owner: DarwinIsabelleContainment,
            _reader: Callable[[], Mapping[int, object]],
        ) -> str | None:
            return terminate(owner, unavailable_snapshot)

        monkeypatch.setattr(
            DarwinIsabelleContainment, "terminate", stop_without_snapshot
        )
    result = process_guard.run_guarded(
        command,
        output=tmp_path / "disconnected.log",
        timeout=5,
        lock_path=tmp_path / "guard.lock",
        environment={**environment, "NC_FAKE_MODE": "orphan"},
    )
    assert result.outcome == "measurement_failed"
    if failure_point == "registration":
        assert result.authenticated_isabelle_groups == 0
        assert not result.cleanup_confirmed
        assert "no authenticated session" in result.detail
        return
    assert result.authenticated_isabelle_groups == 1
    assert "relay failed" in result.detail
    if failure_point == "verification":
        assert not result.cleanup_confirmed
        assert "cleanup snapshot unavailable" in result.detail
        return
    assert authenticated_groups
    assert all(
        record.pgid not in authenticated_groups or record.state.startswith("Z")
        for record in process_guard.process_snapshot().values()
    )
    assert result.cleanup_confirmed, result.detail


def test_unsupported_containment_refuses_before_starting_a_worker(
    tmp_path: Path,
) -> None:
    result = process_guard.run_guarded(
        (sys.executable, _GUARD_CHILD, "exit99"),
        output=tmp_path / "unsupported.log",
        timeout=3,
        lock_path=tmp_path / "guard.lock",
        contain_orphans=True,
    )
    assert result.outcome == "measurement_failed"
    assert result.cleanup_confirmed
    assert result.child_returncode == -1
    assert "requires the local Isabelle build" in result.detail


def test_malformed_isabelle_entry_refuses_before_worker_start(
    tmp_path: Path, fake_isabelle: tuple[tuple[str, ...], dict[str, str]]
) -> None:
    command, environment = fake_isabelle
    malformed = (command[0], "env", "/usr/bin/false", "build")
    result = process_guard.run_guarded(
        malformed,
        output=tmp_path / "malformed.log",
        timeout=3,
        lock_path=tmp_path / "guard.lock",
        environment={**environment, "NC_FAKE_MODE": "success"},
    )
    assert result.outcome == "measurement_failed"
    assert result.cleanup_confirmed
    assert result.child_returncode == -1
    assert "missing Isabelle env entry" in result.detail
