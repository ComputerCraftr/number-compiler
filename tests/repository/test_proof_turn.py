"""Bounded proof turns keep cold dependency work separate from acceptance."""

import tempfile
from dataclasses import replace
from pathlib import Path
from typing import cast

import pytest

from devtools.checks.isabelle_registry import select_proof_sessions
from devtools.checks.isabelle_syntax import session_dependency_closure
from devtools.checks.proof_turn import Job, frontier, rotate, turn_receipt_path


def test_release_turn_accepts_only_private_direct_durable_receipts(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import durable_receipts

    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="proof-turn-", dir=parent) as directory:
        base = Path(directory)
        store = base / "store"
        runs = store / "runs"
        receipt = runs / "receipt"
        receipt.mkdir(parents=True, mode=0o700)
        store.chmod(0o700)
        runs.chmod(0o700)

        def durable_root(_repo: Path) -> Path:
            return store

        def worktrees(*_args: object) -> bytes:
            return b"worktree /example/worktree\0"

        monkeypatch.setattr(durable_receipts, "durable_receipt_root", durable_root)
        monkeypatch.setattr(durable_receipts, "_git", worktrees)
        cwd = tmp_path.resolve()
        local = cwd / "results/runs/probe"
        local.mkdir(parents=True)
        job = Job(cwd, "revision", cwd, cwd, release=True)
        assert turn_receipt_path(job, False, receipt) == receipt
        assert turn_receipt_path(job, True, local) == local
        with pytest.raises(ValueError, match="foreign"):
            turn_receipt_path(job, True, receipt)
        with pytest.raises(ValueError, match="foreign|temporary"):
            turn_receipt_path(job, False, local)
        nested = receipt / "nested"
        nested.mkdir(mode=0o700)
        with pytest.raises(ValueError, match="foreign"):
            turn_receipt_path(job, False, nested)
        alias = runs / "alias"
        alias.symlink_to(receipt, target_is_directory=True)
        with pytest.raises(ValueError, match="foreign"):
            turn_receipt_path(job, False, alias)
        receipt.chmod(0o750)
        with pytest.raises(ValueError, match="private"):
            turn_receipt_path(job, False, receipt)
        receipt.chmod(0o700)
        runs.chmod(0o750)
        with pytest.raises(ValueError, match="0700"):
            turn_receipt_path(job, False, receipt)


def test_selected_proof_turn_keeps_local_receipt_boundary(tmp_path: Path) -> None:
    cwd = tmp_path.resolve()
    local = cwd / "results/runs/probe"
    local.mkdir(parents=True)
    job = Job(cwd, "revision", cwd, cwd, roots=("Example",))
    assert turn_receipt_path(job, False, local) == local
    outside = cwd / "other"
    outside.mkdir()
    with pytest.raises(ValueError, match="foreign"):
        turn_receipt_path(job, False, outside)


def test_rotate_skips_empty_lanes_and_resumes() -> None:
    assert list(rotate(((1, 4, 6), (), (2, 5), (3,)))) == [1, 2, 3, 4, 5, 6]


def test_one_cold_root_cannot_authorize_its_whole_closure() -> None:
    root = Path(__file__).resolve().parents[2]
    job = Job(root, "bad", root, root, ("Double_Reverse_Seed1_Readout",))
    sessions, roots, _ = select_proof_sessions(root / "proofs/isabelle", job.roots)
    cold = session_dependency_closure(sessions, roots)
    assert len(cold) > 3
    parents = {s.name: s.parent for s in sessions}
    chain = [roots[0]]
    while parents[chain[-1]] in parents:
        chain.append(parents[chain[-1]])
    assert len(chain) > 1
    assert frontier(job, tuple(chain)).roots == (chain[-1],)
    assert frontier(job, tuple(chain[:-1])).roots == (chain[-2],)
    for bad in ((), ("unknown",)):
        with pytest.raises(ValueError):
            frontier(job, bad)
    assert "proof-preflight" in job.argv(probe=True)
    assert "proof-release" in replace(job, roots=(), release=True).argv(probe=False)
    with pytest.raises(ValueError, match="require explicit"):
        replace(job, release=True).check()
    with pytest.raises(ValueError, match="stale"):
        job.check()


def test_timeout_resumes_behind_short_turn_and_preserves_first_batch() -> None:
    from devtools.checks.proof_turn import TurnQuarantined, TurnTimedOut, serve

    def worker(name: str, attempt: int) -> str:
        if name == "long" and attempt == 0:
            raise TurnTimedOut
        if name == "bad":
            raise TurnQuarantined
        return "accepted"

    assert list(serve(["long", "short"], worker)) == [
        ("long", "timeout"),
        ("short", "accepted"),
        ("long", "accepted"),
    ]
    with pytest.raises(TurnQuarantined):
        list(serve(["bad", "short"], worker))
    assert list(serve(["cold"], lambda _item, _attempt: "prebuilt", max_turns=2)) == [
        ("cold", "prebuilt"),
        ("cold", "exhausted"),
    ]


def test_profile_job_binds_source_before_admission(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks.process_guard import MEMORY_BUDGET_ENV
    from devtools.checks.validation_policy import ISABELLE_MEMORY_BYTES
    from devtools.maintenance.scheduled_proof import proof_request

    monkeypatch.delenv(MEMORY_BUDGET_ENV, raising=False)

    cache = tmp_path / "cache"
    cache.mkdir()
    executable = tmp_path / "bin" / "isabelle"
    executable.parent.mkdir()
    executable.write_bytes(b"release one")
    job = Job(Path.cwd(), "sha", executable, cache, ("Second", "First"))

    def checked(target: Job) -> None:
        assert target.revision == "sha"

    monkeypatch.setattr(Job, "check", checked)

    def request(target: Job, log: str) -> dict[str, object]:
        return proof_request(
            target,
            profile=tmp_path / "host.json",
            logs=tmp_path / log,
            wait_seconds=30,
            slot=480,
            disk_bytes=2**30,
        )

    one = request(job, "first")
    two = request(replace(job, roots=("First", "Second")), "second")
    assert one["features"] == two["features"] == ["First", "Second"]
    assert one["toolchain"] == two["toolchain"]
    assert one["source"] == "sha"
    assert not (tmp_path / "first").exists()
    claims = one["request"]
    assert isinstance(claims, dict)
    assert claims["memory_bytes"] == ISABELLE_MEMORY_BYTES
    assert claims["wait_seconds"] == 30 and claims["timeout_seconds"] == 540
    assert claims["resources"] == [
        f"cache:{cache.resolve()}",
        f"target:{job.cwd}",
        f"target:{(tmp_path / 'first').resolve()}",
    ]
    resumed = proof_request(
        job,
        profile=tmp_path / "host.json",
        logs=tmp_path / "first",
        wait_seconds=30,
        slot=480,
        disk_bytes=2**30,
        resume_token="a" * 64,
    )
    assert resumed["resume_token"] == "a" * 64
    with pytest.raises(ValueError, match="resume token"):
        proof_request(
            job,
            profile=tmp_path / "host.json",
            logs=tmp_path / "first",
            wait_seconds=30,
            slot=480,
            disk_bytes=2**30,
            resume_token="invalid",
        )
    assert resumed["toolchain"] == one["toolchain"]
    assert resumed["request"] == one["request"]
    executable.write_bytes(b"release two")
    assert request(job, "first")["toolchain"] != one["toolchain"]
    with pytest.raises(ValueError, match="distinct"):
        request(replace(job, roots=("First", "First")), "duplicate")


def test_profile_memory_tracks_guard_and_supervisor(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks.process_guard import MEMORY_BUDGET_ENV
    from devtools.checks.validation_policy import ISABELLE_MEMORY_BYTES
    from devtools.maintenance.scheduled_proof import (
        check_supervisor_settings,
        proof_request,
    )

    def check_revision(job: Job) -> None:
        assert job.revision == "sha"

    monkeypatch.setattr(Job, "check", check_revision)
    exe = tmp_path / "isabelle"
    exe.write_bytes(b"executable")
    job = Job(Path.cwd(), "sha", exe, tmp_path, ("Example",))

    def request() -> dict[str, object]:
        return proof_request(
            job,
            profile=tmp_path / "profile",
            logs=tmp_path / "logs",
            disk_bytes=1,
            wait_seconds=10,
            slot=480,
        )

    monkeypatch.delenv(MEMORY_BUDGET_ENV, raising=False)
    default = request()
    claims = default["request"]
    assert isinstance(claims, dict)
    assert claims["memory_bytes"] == ISABELLE_MEMORY_BYTES
    monkeypatch.setenv(MEMORY_BUDGET_ENV, str(2 * ISABELLE_MEMORY_BYTES))
    assert request()["toolchain"] == default["toolchain"]
    lower = ISABELLE_MEMORY_BYTES // 2
    monkeypatch.setenv(MEMORY_BUDGET_ENV, str(lower))
    limited = request()
    claims = limited["request"]
    assert isinstance(claims, dict) and claims["memory_bytes"] == lower
    assert limited["toolchain"] != default["toolchain"]
    command = limited["command"]
    assert isinstance(command, list)
    argv = cast(list[str], command)
    assert argv[argv.index("--memory-bytes") + 1] == str(lower)
    digest = limited["toolchain"]
    assert isinstance(digest, str)
    check_supervisor_settings(job, digest, lower)
    monkeypatch.setenv(MEMORY_BUDGET_ENV, str(lower - 1))
    with pytest.raises(ValueError, match="memory budget changed"):
        check_supervisor_settings(job, digest, lower)
    monkeypatch.setenv(MEMORY_BUDGET_ENV, str(lower))
    with pytest.raises(ValueError, match="settings changed"):
        check_supervisor_settings(job, str(default["toolchain"]), lower)
    for invalid in ("", "bad", "0", "-1"):
        monkeypatch.setenv(MEMORY_BUDGET_ENV, invalid)
        with pytest.raises(ValueError, match="memory budget"):
            request()


def test_dispatch_process_receipt_and_supervisor(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import os
    import sys

    from devtools.maintenance import scheduled_proof
    from devtools.maintenance.scheduled_proof import dispatch_turn

    fake = tmp_path / "scheduler.py"
    fake.write_text(
        "import json, os, signal, sys\n"
        "assert os.environ.get('PYTHONDONTWRITEBYTECODE') == '1'\n"
        "assert 'PIP_NO_COMPILE' not in os.environ\n"
        "request = json.load(sys.stdin)\n"
        "command = request['command']\n"
        "assert command[command.index('--supervisor') + 1] == str(os.getpid())\n"
        "status = os.environ['FAKE_STATUS']\n"
        "if status == 'oversize': print('x'*65537); sys.exit(1)\n"
        'if status == \'duplicate-key\': print(\'{"status":"failed","status":"passed"}\'); sys.exit(1)\n'
        "if status in ('interrupted', 'deadline'):\n"
        " signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})\n"
        " if status == 'interrupted': os.kill(os.getppid(), signal.SIGTERM)\n"
        " assert signal.sigwait({signal.SIGTERM}) == signal.SIGTERM\n"
        "if status == 'deadline': status = 'timeout'\n"
        "if status == 'mismatch': status = 'passed'; inconsistent = True\n"
        "else: inconsistent = False\n"
        "code = 0 if status == 'passed' else 143 if status == 'interrupted' else None\n"
        "record = {'schema':'dispatch-scheduler-receipt-v1', 'status':status,"
        "'exit_code':code, 'job_id':'a'*32, 'generation':'c'*32, 'scratch':'' if status in ('requeue','duplicate') else '/tmp/run'}\n"
        "if status == 'requeue': record.update(resume_token='b'*64, expires_monotonic=10)\n"
        "print(json.dumps(record))\n"
        "sys.exit(1 if inconsistent else 0 if status == 'passed' else 143 if status == 'interrupted' else 1)\n"
    )
    fake.chmod(0o700)

    def argv(mode: str, *args: str, executable: str | None = None) -> list[str]:
        assert mode == "isolated"
        assert args == ("-m", "dispatch_core.host_lease.scheduler")
        assert executable == sys.executable
        return [sys.executable, "-I", "-B", str(fake)]

    monkeypatch.setattr(scheduled_proof, "python_argv", argv)
    monkeypatch.setenv("DISPATCH_CORE_PYTHON", sys.executable)
    monkeypatch.setenv("PIP_NO_COMPILE", "1")
    monkeypatch.setattr(scheduled_proof, "_DISPATCH_SLACK_SECONDS", 0)
    for status, expected in (
        ("passed", 0),
        ("requeue", 75),
        ("duplicate", 75),
        ("interrupted", 1),
    ):
        monkeypatch.setenv("FAKE_STATUS", status)
        result, actual = dispatch_turn(
            {
                "command": ["python", "--supervisor", "0"],
                "request": {"wait_seconds": 1, "timeout_seconds": 1},
            }
        )
        assert result["status"] == status and actual == expected
    monkeypatch.setenv("FAKE_STATUS", "deadline")
    result, actual = dispatch_turn(
        {
            "command": ["python", "--supervisor", "0"],
            "request": {"wait_seconds": 1, "timeout_seconds": 1},
        }
    )
    assert result["status"] == "timeout" and actual == 1
    monkeypatch.setenv("FAKE_STATUS", "mismatch")
    with pytest.raises(ValueError, match="disagree"):
        dispatch_turn(
            {
                "command": ["python", "--supervisor", "0"],
                "request": {"wait_seconds": 1, "timeout_seconds": 1},
            }
        )
    monkeypatch.setenv("FAKE_STATUS", "duplicate-key")
    with pytest.raises(ValueError, match="duplicate scheduler receipt"):
        dispatch_turn(
            {
                "command": ["python", "--supervisor", "0"],
                "request": {"wait_seconds": 1, "timeout_seconds": 1},
            }
        )
    monkeypatch.setenv("FAKE_STATUS", "oversize")
    with pytest.raises(ValueError, match="receipt too large"):
        dispatch_turn(
            {
                "command": ["python", "--supervisor", "0"],
                "request": {"wait_seconds": 1, "timeout_seconds": 1},
            }
        )
    monkeypatch.setenv("DISPATCH_CORE_PYTHON", "relative/python")
    with pytest.raises(ValueError, match="absolute"):
        dispatch_turn(
            {
                "command": ["python", "--supervisor", str(os.getpid())],
                "request": {"wait_seconds": 1, "timeout_seconds": 1},
            }
        )
