"""Immutable, bounded base reads for the Isabelle whitespace ratchet."""

import subprocess
from pathlib import Path

import pytest

from devtools.checks import isabelle_format_ratchet as ratchet


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(("git", *args), cwd=root)


def repository(tmp_path: Path) -> tuple[Path, str]:
    subprocess.run(("git", "init", "-q", str(tmp_path)), check=True)
    git(tmp_path, "config", "user.email", "proof@example.invalid")
    git(tmp_path, "config", "user.name", "Proof Test")
    proof = tmp_path / "proofs/isabelle"
    proof.mkdir(parents=True)
    (proof / "old.thy").write_bytes(b"old theory\n")
    (proof / "move.ML").write_bytes(b"old ml\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "base")
    return proof, git(tmp_path, "rev-parse", "HEAD").decode().strip()


def test_snapshot_reads_base_modification_rename_and_untracked(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    proof, base = repository(tmp_path)
    (proof / "old.thy").write_bytes(b"new theory\n")
    git(tmp_path, "mv", "proofs/isabelle/move.ML", "proofs/isabelle/renamed.ML")
    (proof / "fresh.sml").write_bytes(b"new ml\n")
    calls: list[tuple[str, ...]] = []
    real_git = ratchet.snapshot_git

    def counted(root: Path, *args: str) -> bytes:
        calls.append(args)
        return real_git(root, *args)

    monkeypatch.setattr(ratchet, "snapshot_git", counted)
    rows = {
        name: (before, after, mode)
        for name, before, after, mode in ratchet.changed_sources(tmp_path, base)
    }
    assert rows["proofs/isabelle/old.thy"] == (
        b"old theory\n",
        b"new theory\n",
        "outer",
    )
    assert rows["proofs/isabelle/renamed.ML"] == (b"old ml\n", b"old ml\n", "ml")
    assert rows["proofs/isabelle/fresh.sml"] == (b"", b"new ml\n", "ml")
    assert [args[0] for args in calls] == ["rev-parse", "diff", "ls-files", "ls-tree"]


def test_snapshot_rejects_symlink_replacement_and_invalid_base(tmp_path: Path) -> None:
    proof, base = repository(tmp_path)
    (proof / "old.thy").unlink()
    (proof / "old.thy").symlink_to(proof / "move.ML")
    with pytest.raises(ValueError):
        ratchet.changed_sources(tmp_path, base)
    with pytest.raises(subprocess.CalledProcessError):
        ratchet.changed_sources(tmp_path, "does-not-exist")


def test_base_ignores_git_replacement(tmp_path: Path) -> None:
    proof, base = repository(tmp_path)
    (proof / "old.thy").write_bytes(b"replacement commit\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "replacement")
    replacement = git(tmp_path, "rev-parse", "HEAD").decode().strip()
    git(tmp_path, "replace", base, replacement)
    (proof / "old.thy").write_bytes(b"working tree\n")
    rows = ratchet.changed_sources(tmp_path, base)
    match = [row for row in rows if row[0] == "proofs/isabelle/old.thy"]
    assert match == [
        ("proofs/isabelle/old.thy", b"old theory\n", b"working tree\n", "outer")
    ]


def test_unknown_change_status_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _, base = repository(tmp_path)
    real_git = ratchet.snapshot_git

    def malformed(root: Path, *args: str) -> bytes:
        if args[0] == "diff":
            return b"U\0proofs/isabelle/old.thy\0"
        return real_git(root, *args)

    monkeypatch.setattr(ratchet, "snapshot_git", malformed)
    with pytest.raises(ValueError, match="unsupported proof change"):
        ratchet.changed_sources(tmp_path, base)


def test_many_changed_files_use_one_batched_reader(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    proof, _ = repository(tmp_path)
    for i in range(24):
        (proof / f"part{i}.thy").write_text(f"old {i}\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "more files")
    base = git(tmp_path, "rev-parse", "HEAD").decode().strip()
    for i in range(24):
        (proof / f"part{i}.thy").write_text(f"new {i}\n")
    calls: list[tuple[str, ...]] = []
    from verified_tooling.git_support.git_snapshot import read_objects as real_read

    def counted(root: Path, oids: list[str], kind: str, **limits: int) -> list[bytes]:
        calls.append(tuple(oids))
        return real_read(root, oids, kind, **limits)

    monkeypatch.setattr(ratchet, "read_objects", counted)
    assert len(ratchet.changed_sources(tmp_path, base)) == 24
    assert len(calls) == 1 and len(calls[0]) == 24
