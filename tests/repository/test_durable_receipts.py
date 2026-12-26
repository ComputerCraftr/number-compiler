"""New release receipts must survive cleanup of temporary worktrees."""

import hashlib
import os
import stat
import subprocess
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import cast

import pytest

from devtools.checks import durable_receipts
from tests.support.private_attributes import private_test_attribute


def test_serialized_volatile_references_are_rejected() -> None:
    for path in ("/tmp", "/private/tmp", "/var/folders", "/private/var/folders"):
        assert durable_receipts.contains_volatile_reference(f'{{"path": "{path}"}}')
        assert durable_receipts.contains_volatile_reference(f'{{"path": "{path}/x"}}')
    assert not durable_receipts.contains_volatile_reference(
        '{"path": "/usr/include/x"}'
    )


def test_active_handoff_requires_persistent_named_clean_source(tmp_path: Path) -> None:
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="handoff-", dir=parent) as name:
        root = Path(name) / "source"
        root.mkdir()

        def git(*args: str) -> str:
            return subprocess.check_output(
                ("git", "-C", str(root), *args), text=True
            ).strip()

        git("init", "-q", "-b", "handoff-test")
        git("config", "user.email", "fixture@example.invalid")
        git("config", "user.name", "Fixture")
        (root / "plan.txt").write_text("approved plan\n")
        git("add", "plan.txt")
        git("commit", "-q", "-m", "test: create handoff fixture")
        revision = git("rev-parse", "HEAD")
        digest = hashlib.sha256(b"approved plan\n").hexdigest()

        def check(
            *,
            plan: Path | None = None,
            plan_sha256: str | None = None,
            archive_root: Path | None = None,
        ) -> Path:
            return durable_receipts.require_active_handoff(
                root,
                root,
                revision,
                branch="refs/heads/handoff-test",
                plan=plan,
                plan_sha256=plan_sha256,
                archive_root=archive_root,
            )

        assert check(plan=Path("plan.txt"), plan_sha256=digest) == root.resolve()
        with pytest.raises(ValueError, match="digest"):
            check(plan=Path("plan.txt"), plan_sha256="0" * 64)
        with pytest.raises(ValueError, match="archive"):
            check(archive_root=root.parent)
        with pytest.raises(ValueError, match="changed"):
            durable_receipts.require_active_handoff(
                root, root, "0" * 40, branch="refs/heads/handoff-test"
            )
        alias = tmp_path / "source"
        alias.symlink_to(root, target_is_directory=True)
        with pytest.raises(ValueError, match="temporary"):
            durable_receipts.require_active_handoff(
                root, alias, revision, branch="refs/heads/handoff-test"
            )
        with pytest.raises(ValueError, match="tracked"):
            check(plan=Path("missing.txt"), plan_sha256=digest)
        (root / "untracked.txt").write_text("dirty")
        with pytest.raises(ValueError, match="dirty"):
            check()
        (root / "untracked.txt").unlink()
        (root / "plan.txt").write_text("changed\n")
        with pytest.raises(ValueError, match="dirty"):
            check()
        git("checkout", "--", "plan.txt")
        git("checkout", "-q", "--detach")
        with pytest.raises(ValueError, match="verified"):
            check()


def _example_worktree(*_args: object) -> bytes:
    return b"worktree /example/worktree\0"


def test_first_use_store_is_private_and_existing_unsafe_root_is_refused(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    monkeypatch.setattr(durable_receipts, "_git", _example_worktree)
    with tempfile.TemporaryDirectory(prefix="store-", dir=parent) as name:
        base = Path(name)
        root = base / "new" / "nested" / "repo-key"
        monkeypatch.setenv("NUMBER_COMPILER_RECEIPT_ROOT", str(root))
        previous = os.umask(0o027)
        try:
            runs = durable_receipts.ensure_private_run_store(Path("/example/worktree"))
        finally:
            os.umask(previous)
        assert runs == root / "runs"
        assert stat.S_IMODE(root.stat().st_mode) == 0o700
        assert stat.S_IMODE(runs.stat().st_mode) == 0o700
        assert (
            durable_receipts.ensure_private_run_store(Path("/example/worktree")) == runs
        )

        unsafe = base / "unsafe"
        unsafe.mkdir(mode=0o750)
        unsafe.chmod(0o750)
        monkeypatch.setenv("NUMBER_COMPILER_RECEIPT_ROOT", str(unsafe))
        with pytest.raises(ValueError, match="mode 0700"):
            durable_receipts.ensure_private_run_store(Path("/example/worktree"))
        assert stat.S_IMODE(unsafe.stat().st_mode) == 0o750
        assert not (unsafe / "runs").exists()

        (runs).chmod(0o750)
        monkeypatch.setenv("NUMBER_COMPILER_RECEIPT_ROOT", str(root))
        with pytest.raises(ValueError, match="mode 0700"):
            durable_receipts.ensure_private_run_store(Path("/example/worktree"))
        assert stat.S_IMODE(runs.stat().st_mode) == 0o750

        alias = base / "alias"
        alias.symlink_to(root, target_is_directory=True)
        monkeypatch.setenv("NUMBER_COMPILER_RECEIPT_ROOT", str(alias))
        with pytest.raises((OSError, ValueError)):
            durable_receipts.ensure_private_run_store(Path("/example/worktree"))


def test_reject_temporary_roots_and_symlink_alias(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(durable_receipts, "_git", _example_worktree)
    for name in (
        "/tmp/a",
        "/private/tmp/a",
        "/var/folders/a",
        "/private/var/folders/a",
    ):
        with pytest.raises(ValueError, match="temporary"):
            durable_receipts.require_durable_receipt_root(
                Path(name), Path("/example/worktree")
            )
    alias = tmp_path / "alias"
    alias.symlink_to(Path("/private/tmp"), target_is_directory=True)
    with pytest.raises(ValueError, match="temporary"):
        durable_receipts.require_durable_receipt_root(
            alias / "receipt", Path("/example/worktree")
        )


def test_reject_worktree_and_accept_durable_root(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    worktree = Path.home() / "worktree-example"

    def worktree_inventory(*_args: object) -> bytes:
        return f"worktree {worktree}\0".encode()

    monkeypatch.setattr(durable_receipts, "_git", worktree_inventory)
    with pytest.raises(ValueError, match="worktree"):
        durable_receipts.require_durable_receipt_root(worktree / "results", worktree)
    durable = Path.home() / ".local/share/number-compiler/test-receipts"
    assert (
        durable_receipts.require_durable_receipt_root(durable, worktree)
        == durable.resolve()
    )


def test_empty_worktree_inventory_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    def empty_inventory(*_args: object) -> bytes:
        return b""

    monkeypatch.setattr(durable_receipts, "_git", empty_inventory)
    with pytest.raises(ValueError, match="identify"):
        durable_receipts.require_durable_receipt_root(
            Path.home() / "receipts", Path.home()
        )


def test_descriptor_publication_rejects_replaced_parent(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import tempfile
    from collections.abc import Callable
    from typing import cast

    from tests.support.private_attributes import private_test_attribute

    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, mode=0o700, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="race-", dir=parent) as name:
        base = Path(name)
        owned, outside = base / "owned", base / "outside"
        owned.mkdir(mode=0o700)
        outside.mkdir(mode=0o700)
        previous = cast(
            Callable[[int, Path, Path], None],
            private_test_attribute(durable_receipts, "_check_directory_identity"),
        )
        seen = 0

        def change_on_second_check(fd: int, path: Path, repository: Path) -> None:
            nonlocal seen
            seen += 1
            if seen == 2:
                owned.rename(base / "retired")
                owned.symlink_to(outside, target_is_directory=True)
            previous(fd, path, repository)

        monkeypatch.setattr(
            durable_receipts, "_check_directory_identity", change_on_second_check
        )
        with pytest.raises((OSError, ValueError)):
            durable_receipts.write_durable_receipt(
                owned / "origin.json", b"verified", Path.cwd()
            )
        assert not list(outside.iterdir())
        assert not list((base / "retired").iterdir())


def _archive_test_context() -> tuple[Path, Callable[..., bytes]]:
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    return parent, cast(
        Callable[..., bytes], private_test_attribute(durable_receipts, "_git")
    )


def test_archive_checks_worktrees_at_seal_not_per_object(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    parent, original = _archive_test_context()
    count = 0

    def counted(repository: Path, *args: str) -> bytes:
        nonlocal count
        count += 1
        return original(repository, *args)

    monkeypatch.setattr(durable_receipts, "_git", counted)
    with tempfile.TemporaryDirectory(prefix="archive-", dir=parent) as name:
        with durable_receipts.DurableArchive(
            Path(name) / "archive", Path.cwd()
        ) as archive:
            initial = count
            for i in range(12):
                archive.write(f"objects/{i}", str(i).encode())
            assert count == initial
            archive.write("index.json", b"index")
            after_index = count
            assert after_index == initial + 4
        assert count == after_index + 2


def test_archive_rejects_changed_worktrees_before_index(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    parent, original = _archive_test_context()
    with tempfile.TemporaryDirectory(prefix="archive-", dir=parent) as name:
        root = Path(name) / "archive"
        with durable_receipts.DurableArchive(root, Path.cwd()) as archive:
            archive.write("objects/a", b"a")

            def changed_inventory(repo: Path, *args: str) -> bytes:
                return original(repo, *args) + b"worktree /new/checkout\0\0"

            monkeypatch.setattr(durable_receipts, "_git", changed_inventory)
            with pytest.raises(ValueError, match="inventory changed"):
                archive.write("index.json", b"index")
            assert not (root / "index.json").exists()
            monkeypatch.setattr(durable_receipts, "_git", original)


def test_anchored_run_refuses_replaced_directory() -> None:
    import tempfile

    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="run-race-", dir=parent) as name:
        base = Path(name)
        root, other = base / "run", base / "other"
        other.mkdir(mode=0o700)
        owner = durable_receipts.AnchoredRun(root, Path.cwd())
        try:
            owner.write("manifest.json", b"first", replace=True)
            owner.write("manifest.json", b"second", replace=True)
            assert (root / "manifest.json").read_bytes() == b"second"
            root.rename(base / "retired")
            root.symlink_to(other, target_is_directory=True)
            with pytest.raises((OSError, ValueError)):
                owner.write("manifest.json", b"forged", replace=True)
            assert not list(other.iterdir())
            assert (base / "retired/manifest.json").read_bytes() == b"second"
        finally:
            owner.close()


def test_scratch_promotion_requires_matching_digest_and_regular_file(
    tmp_path: Path,
) -> None:
    import hashlib
    import tempfile

    from devtools.runs import EvidenceRun

    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, mode=0o700, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="run-", dir=parent) as name:
        run = EvidenceRun(
            root=Path.cwd(),
            output_dir=Path(name) / "run",
            durable_repository=Path.cwd(),
        )
        try:
            source = tmp_path / "output"
            source.write_bytes(b"completed log")
            with pytest.raises(ValueError, match="digest"):
                run.promote_scratch("mismatch.log", source, 1024, "0" * 64)
            assert not (run.path / "mismatch.log").exists()
            expected = hashlib.sha256(source.read_bytes()).hexdigest()
            assert (
                run.promote_scratch("accepted.log", source, 1024, expected) == expected
            )
            assert (run.path / "accepted.log").read_bytes() == b"completed log"
            source.unlink()
            source.symlink_to(run.path / "accepted.log")
            with pytest.raises((OSError, ValueError)):
                run.promote_scratch("symlink.log", source, 1024, expected)
            assert not (run.path / "symlink.log").exists()
        finally:
            run.finish("interrupted")
            run.close_durable()
