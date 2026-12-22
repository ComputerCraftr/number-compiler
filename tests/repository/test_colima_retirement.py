"""Guest retirement uses only the named, labeled container on its pinned daemon."""

from __future__ import annotations

import fcntl
import json
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from devtools.checks import colima_retirement as colima
from devtools.checks.proof_turn import TurnQuarantined, TurnTimedOut

CID = "a" * 64


class DockerCLI:
    def __init__(self) -> None:
        self.context = "colima"
        self.endpoint = "unix:///colima.sock"
        self.daemon = "daemon-a"
        self.name = ""
        self.nonce = ""
        self.present = False
        self.fail = False
        self.removed: list[str] = []
        self.lease: Path | None = None

    def __call__(
        self, argv: tuple[str, ...], **_kwargs: object
    ) -> subprocess.CompletedProcess[str]:
        if self.fail:
            raise subprocess.CalledProcessError(1, argv)
        args = argv[1:]
        if args == ("context", "show"):
            out = self.context
        elif args[:2] == ("context", "inspect"):
            out = json.dumps(self.endpoint)
        elif "info" in args:
            out = self.daemon
        elif "ps" in args:
            kind, value = args[-1].split("=", 1)
            match = (
                kind == "id"
                and value == CID
                or kind == "label"
                and value == f"org.numbercompiler.validation-turn={self.nonce}"
                or kind == "name"
                and value == f"^/{self.name}$"
            )
            out = CID if self.present and match else ""
        elif "inspect" in args:
            out = f"/{self.name} {self.nonce}"
        elif "rm" in args:
            if self.lease is not None:
                with self.lease.open("a+b") as stream:
                    with pytest.raises(BlockingIOError):
                        fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.removed.append(args[-1])
            self.present = False
            out = args[-1]
        else:
            raise AssertionError(args)
        return subprocess.CompletedProcess(argv, 0, out, "")


def _prepare(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> tuple[colima.ColimaFence, DockerCLI]:
    cli = DockerCLI()
    monkeypatch.setattr("devtools.checks.colima_retirement.subprocess.run", cli)
    fence = colima.ColimaFence.prepare("colima", tmp_path)
    cli.name, cli.nonce = fence.name, fence.nonce
    return fence, cli


def test_named_labeled_container_is_removed_before_completed_turn(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    fence, cli = _prepare(monkeypatch, tmp_path)
    cli.lease = tmp_path / "lease"

    def guard(argv: tuple[str, ...], **_kwargs: object) -> SimpleNamespace:
        assert argv[argv.index("--name") + 1] == fence.name
        assert argv[argv.index("--label") + 1].endswith(fence.nonce)
        assert argv[argv.index("--cidfile") + 1] == str(fence.cidfile)
        fence.cidfile.write_text(CID)
        cli.present = True
        return SimpleNamespace(
            outcome="completed", cleanup_confirmed=True, child_returncode=0
        )

    monkeypatch.setattr("devtools.checks.proof_turn.run_guarded", guard)
    assert (
        colima.run_colima_turn(
            fence,
            "offline-image",
            ("true",),
            tmp_path,
            tmp_path / "lease",
            tmp_path / "out",
        )
        == 0
    )
    assert cli.removed == [CID] and not cli.present
    assert not (tmp_path / "lease.quarantine").exists()


def test_timeout_retires_guest_before_releasing_turn(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    fence, cli = _prepare(monkeypatch, tmp_path)

    def guard(*_args: object, **_kwargs: object) -> SimpleNamespace:
        fence.cidfile.write_text(CID)
        cli.present = True
        return SimpleNamespace(
            outcome="timeout", cleanup_confirmed=True, child_returncode=1
        )

    monkeypatch.setattr("devtools.checks.proof_turn.run_guarded", guard)
    with pytest.raises(TurnTimedOut):
        colima.run_colima_turn(
            fence,
            "offline-image",
            ("true",),
            tmp_path,
            tmp_path / "lease",
            tmp_path / "out",
        )
    assert cli.removed == [CID]
    assert not (tmp_path / "lease.quarantine").exists()


def test_unconfirmed_host_cleanup_still_retires_guest_and_quarantines(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    fence, cli = _prepare(monkeypatch, tmp_path)

    def guard(*_args: object, **_kwargs: object) -> SimpleNamespace:
        fence.cidfile.write_text(CID)
        cli.present = True
        return SimpleNamespace(
            outcome="timeout", cleanup_confirmed=False, child_returncode=1
        )

    monkeypatch.setattr("devtools.checks.proof_turn.run_guarded", guard)
    with pytest.raises(TurnQuarantined):
        colima.run_colima_turn(
            fence,
            "offline-image",
            ("true",),
            tmp_path,
            tmp_path / "lease",
            tmp_path / "out",
        )
    assert cli.removed == [CID]
    assert (tmp_path / "lease.quarantine").exists()


def test_changed_daemon_before_launch_starts_no_worker(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    fence, cli = _prepare(monkeypatch, tmp_path)
    cli.daemon = "replacement"

    def forbidden(*_args: object, **_kwargs: object) -> SimpleNamespace:
        raise AssertionError("worker must not launch")

    monkeypatch.setattr("devtools.checks.proof_turn.run_guarded", forbidden)
    with pytest.raises(RuntimeError, match="pinned Docker daemon changed"):
        colima.run_colima_turn(
            fence,
            "offline-image",
            ("true",),
            tmp_path,
            tmp_path / "lease",
            tmp_path / "out",
        )
    assert not cli.removed


@pytest.mark.parametrize(
    "failure", ("missing", "foreign", "daemon", "context", "unreachable")
)
def test_uncertain_guest_quarantines_without_removing_foreign_container(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, failure: str
) -> None:
    fence, cli = _prepare(monkeypatch, tmp_path)

    def guard(*_args: object, **_kwargs: object) -> SimpleNamespace:
        if failure != "missing":
            fence.cidfile.write_text(CID)
        cli.present = True
        if failure == "foreign":
            cli.nonce = "different"
        elif failure == "daemon":
            cli.daemon = "daemon-b"
        elif failure == "context":
            cli.context = "other"
        elif failure == "unreachable":
            cli.fail = True
        return SimpleNamespace(
            outcome="completed", cleanup_confirmed=True, child_returncode=0
        )

    monkeypatch.setattr("devtools.checks.proof_turn.run_guarded", guard)
    with pytest.raises(TurnQuarantined):
        colima.run_colima_turn(
            fence,
            "offline-image",
            ("true",),
            tmp_path,
            tmp_path / "lease",
            tmp_path / "out",
        )
    assert not cli.removed
    assert (tmp_path / "lease.quarantine").exists()
