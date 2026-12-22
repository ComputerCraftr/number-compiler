"""Cooperative turns retain one live owner and reject failed handoffs."""

import socket
import threading
from collections.abc import Generator
from contextlib import closing
from pathlib import Path
from typing import cast

import pytest

from devtools.checks import python_cooperative
from devtools.checks.python_cooperative import PythonTurn
from devtools.runs import EvidenceRun


def test_python_turn_handshake_and_drift(monkeypatch: pytest.MonkeyPatch) -> None:
    current = [1]
    monkeypatch.setattr(python_cooperative, "_snapshot", lambda *_: (current[0],))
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


def test_python_turn_refuses_closed_controller(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(python_cooperative, "_snapshot", lambda *_: (1,))
    client, controller = socket.socketpair()
    with closing(client), closing(controller):
        controller.shutdown(socket.SHUT_WR)
        turn = PythonTurn(cast(EvidenceRun, object()), Path("."), client.fileno())
        with pytest.raises(ValueError, match="closed"):
            turn("mypy")


def test_python_release_entry_routes_only_quality_turns(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from argparse import Namespace
    from contextlib import contextmanager

    from devtools.checks import release
    from tests.support.git_repositories import commit_fixture

    root = tmp_path / "repo"
    root.mkdir()
    (root / "source.txt").write_text("fixture\n")
    commit_fixture(root)
    events: list[str] = []

    class Hook:
        def __init__(self, _run: object, _root: Path, fd: int) -> None:
            assert fd == 9

        def __call__(self, name: str) -> None:
            events.append(name)

    def fake_quality(
        _run: object, *, acceptance: bool, workers: int, on_turn: Hook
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
    monkeypatch.setattr(release, "pytest_suite", lambda *_a, **_k: True)
    options = Namespace(
        output_dir=tmp_path / "run",
        suite="python",
        workers=1,
        select=[],
        timings=[],
        profile=False,
        unit_only=False,
        python_turn_fd=9,
    )
    status, _run = release._run(root, root, options, True)
    assert status == 0
    assert events == [
        "pyright-0001",
        "quality-finished",
        "package-start",
        "package-finished",
    ]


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
    monkeypatch.setattr(python_cooperative, "node_executable", lambda: None)
    monkeypatch.setattr(
        "devtools.checks.python_cooperative.shutil.which", lambda _name: None
    )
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
