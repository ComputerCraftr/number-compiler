"""New release receipts must survive cleanup of temporary worktrees."""

from pathlib import Path

import pytest

from devtools.checks import durable_receipts


def test_reject_temporary_roots_and_symlink_alias(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(
        durable_receipts, "_git", lambda *_args: b"worktree /example/worktree\0"
    )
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
    monkeypatch.setattr(
        durable_receipts, "_git", lambda *_args: f"worktree {worktree}\0".encode()
    )
    with pytest.raises(ValueError, match="worktree"):
        durable_receipts.require_durable_receipt_root(worktree / "results", worktree)
    durable = Path.home() / ".local/share/number-compiler/test-receipts"
    assert (
        durable_receipts.require_durable_receipt_root(durable, worktree)
        == durable.resolve()
    )


def test_empty_worktree_inventory_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(durable_receipts, "_git", lambda *_args: b"")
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


def test_archive_checks_worktrees_at_seal_not_per_object(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import tempfile
    from collections.abc import Callable
    from typing import cast

    from tests.support.private_attributes import private_test_attribute

    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    original = cast(
        Callable[..., bytes], private_test_attribute(durable_receipts, "_git")
    )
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
    import tempfile
    from collections.abc import Callable
    from typing import cast

    from tests.support.private_attributes import private_test_attribute

    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    original = cast(
        Callable[..., bytes], private_test_attribute(durable_receipts, "_git")
    )
    with tempfile.TemporaryDirectory(prefix="archive-", dir=parent) as name:
        root = Path(name) / "archive"
        with durable_receipts.DurableArchive(root, Path.cwd()) as archive:
            archive.write("objects/a", b"a")
            monkeypatch.setattr(
                durable_receipts,
                "_git",
                lambda repo, *args: (
                    original(repo, *args) + b"worktree /new/checkout\0\0"
                ),
            )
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
