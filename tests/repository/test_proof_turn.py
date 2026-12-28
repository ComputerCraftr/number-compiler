"""Bounded proof turns keep cold dependency work separate from acceptance."""

import tempfile
from dataclasses import replace
from pathlib import Path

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
    from devtools.checks.validation_policy import ISABELLE_MEMORY_BYTES
    from devtools.maintenance.scheduled_proof import proof_request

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
    executable.write_bytes(b"release two")
    assert request(job, "first")["toolchain"] != one["toolchain"]
    with pytest.raises(ValueError, match="distinct"):
        request(replace(job, roots=("First", "First")), "duplicate")
