"""Cooperative turns retain one live owner and reject failed handoffs."""

import socket
import tempfile
import threading
from collections.abc import Generator
from contextlib import closing
from pathlib import Path
from typing import cast

import pytest

from devtools.checks import python_cooperative
from devtools.checks.python_cooperative import PythonTurn
from devtools.runs import EvidenceRun


@pytest.fixture
def coordinator_environment(monkeypatch: pytest.MonkeyPatch) -> None:
    """Model the unleased controller for socket-only checks within guarded pytest."""
    from devtools.checks.process_guard import (
        GUARDED_COMMAND_ENV,
        GUARDED_PARENT_PID_ENV,
    )

    monkeypatch.delenv(GUARDED_COMMAND_ENV, raising=False)
    monkeypatch.delenv(GUARDED_PARENT_PID_ENV, raising=False)


@pytest.mark.usefixtures("coordinator_environment")
def test_python_turn_handshake_and_drift(monkeypatch: pytest.MonkeyPatch) -> None:
    current = [1]

    def snapshot(*_args: object) -> tuple[int]:
        return (current[0],)

    monkeypatch.setattr(python_cooperative, "_snapshot", snapshot)
    run = cast(EvidenceRun, object())
    for drift in (False, True):
        client, controller = socket.socketpair()
        with closing(client), closing(controller):

            def resume(changed: bool = drift, peer: socket.socket = controller) -> None:
                assert peer.recv(100) == b"quality-independent\n"
                if changed:
                    current[0] += 1
                peer.sendall(b"C")

            thread = threading.Thread(target=resume)
            thread.start()
            turn = PythonTurn(run, Path("."), client.fileno())
            if drift:
                with pytest.raises(ValueError, match="changed"):
                    turn("quality-independent")
            else:
                turn("quality-independent")
            thread.join()


@pytest.mark.usefixtures("coordinator_environment")
def test_python_turn_refuses_closed_controller(monkeypatch: pytest.MonkeyPatch) -> None:
    def snapshot(*_args: object) -> tuple[int]:
        return (1,)

    monkeypatch.setattr(python_cooperative, "_snapshot", snapshot)
    client, controller = socket.socketpair()
    with closing(client), closing(controller):
        controller.shutdown(socket.SHUT_WR)
        turn = PythonTurn(cast(EvidenceRun, object()), Path("."), client.fileno())
        with pytest.raises(ValueError, match="closed"):
            turn("mypy")


def test_python_release_entry_routes_only_quality_turns(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, request: pytest.FixtureRequest
) -> None:
    from argparse import Namespace
    from contextlib import contextmanager

    from devtools.checks import durable_receipts, release
    from tests.support.git_repositories import commit_fixture

    root = tmp_path / "repo"
    root.mkdir()
    (root / "source.txt").write_text("fixture\n")
    commit_fixture(root)
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    durable = tempfile.TemporaryDirectory(prefix="cooperative-", dir=parent)
    request.addfinalizer(durable.cleanup)
    store = Path(durable.name) / "store"
    store.mkdir(mode=0o700)
    (store / "runs").mkdir(mode=0o700)

    def durable_root(_root: Path) -> Path:
        return store

    monkeypatch.setattr(durable_receipts, "durable_receipt_root", durable_root)
    events: list[str] = []

    class Hook:
        def __init__(self, _run: object, _root: Path, fd: int) -> None:
            assert fd == 9

        def __call__(self, name: str) -> None:
            events.append(name)

    def fake_quality(
        _run: object,
        *,
        acceptance: bool,
        workers: int,
        on_turn: Hook,
        **_kwargs: object,
    ) -> bool:
        assert acceptance and workers
        on_turn("pyright-0001")
        events.append("quality-finished")
        return True

    @contextmanager
    def fake_native(*_args: object, **_kwargs: object) -> Generator[bool, None, None]:
        events.append("package-start")
        yield True
        events.append("package-finished")

    monkeypatch.setattr(python_cooperative, "PythonTurn", Hook)
    monkeypatch.setattr(release, "quality", fake_quality)
    monkeypatch.setattr(release, "acceptance_native", fake_native)

    def fake_suite(*_args: object, **_kwargs: object) -> bool:
        return True

    monkeypatch.setattr(release, "pytest_suite", fake_suite)
    options = Namespace(
        output_dir=store / "runs" / "run",
        suite="python",
        workers=1,
        select=[],
        timings=[],
        profile=False,
        unit_only=False,
        python_turn_fd=9,
    )
    status, _run = release.run_release(root, root, options, True)
    assert status == 0
    assert events == [
        "pyright-0001",
        "quality-finished",
        "package-start",
        "package-finished",
    ]


@pytest.mark.usefixtures("coordinator_environment")
def test_python_turn_detects_real_evidence_mutation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from types import SimpleNamespace

    from tests.support.git_repositories import commit_fixture

    root = tmp_path / "repo"
    root.mkdir()
    (root / "source").write_text("source\n")
    commit_fixture(root)
    evidence = tmp_path / "evidence"
    evidence.mkdir()
    report = evidence / "quality.log"
    report.write_text("passed\n")
    run = cast(EvidenceRun, SimpleNamespace(root=root, path=evidence))

    def missing(_root: Path) -> Path:
        raise FileNotFoundError("no bundle in synthetic checkout")

    monkeypatch.setattr(python_cooperative, "node_executable", lambda: None)
    monkeypatch.setattr(python_cooperative, "pyright_entrypoint", missing)
    client, controller = socket.socketpair()
    with closing(client), closing(controller):

        def change_evidence() -> None:
            assert controller.recv(100) == b"mypy\n"
            report.write_text("replaced\n")
            controller.sendall(b"C")

        thread = threading.Thread(target=change_evidence)
        thread.start()
        with pytest.raises(ValueError, match="changed"):
            PythonTurn(run, root, client.fileno())("mypy")
        thread.join()


@pytest.mark.usefixtures("coordinator_environment")
def test_python_turn_rejects_inherited_or_stale_guard(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from devtools.checks.process_guard import (
        GUARDED_COMMAND_ENV,
        GUARDED_PARENT_PID_ENV,
    )

    client, controller = socket.socketpair()
    with closing(client), closing(controller):
        for key in (GUARDED_COMMAND_ENV, GUARDED_PARENT_PID_ENV):
            with monkeypatch.context() as patch:
                patch.setenv(key, "stale-or-live")
                with pytest.raises(ValueError, match="inherited guard lease"):
                    PythonTurn(cast(EvidenceRun, object()), Path("."), client.fileno())


def test_native_turns_stop_after_failure(monkeypatch: pytest.MonkeyPatch) -> None:
    from types import SimpleNamespace

    from devtools.checks import native_quality_stages as native

    rows: list[dict[str, object]] = []
    run = cast(
        EvidenceRun, SimpleNamespace(root=Path("."), path=Path("."), record=rows.append)
    )

    def verify(*_args: object) -> None:
        return None

    monkeypatch.setattr(native, "verify_native_quality_shards", verify)
    calls: list[str] = []

    def execute(_run: object, name: str, *_args: object, **_kwargs: object) -> bool:
        return name != "native-quality-3"

    assert not native.native_quality_stages(
        run, execute, acceptance=True, on_shard=calls.append
    )
    assert calls == ["native-quality-0", "native-quality-1", "native-quality-2"]


@pytest.mark.parametrize("kind", ["native", "pure"])
def test_installed_turn_binds_only_base_python_links(tmp_path: Path, kind: str) -> None:
    import sys

    folder = (
        tmp_path / f"package-{kind}/checks/package_release/installed/environment/bin"
    )
    folder.mkdir(parents=True)
    link = folder / "python"
    link.symlink_to(sys.executable)
    assert python_cooperative.evidence_signature(tmp_path, link)
    unexpected = tmp_path / "report"
    unexpected.symlink_to(sys.executable)
    with pytest.raises(ValueError, match="unexpected"):
        python_cooperative.evidence_signature(tmp_path, unexpected)
    link.unlink()
    other = tmp_path / "substitute"
    other.write_bytes(b"")
    link.symlink_to(other)
    with pytest.raises(ValueError, match="unexpected"):
        python_cooperative.evidence_signature(tmp_path, link)
