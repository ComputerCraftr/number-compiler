"""Offline checks for the fenced Linux smoke's admission and evidence gates."""

from __future__ import annotations

import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

import pytest

from devtools.checks import linux_release_smoke as smoke
from devtools.checks.artifact_promotion import snapshot_selected
from devtools.checks.colima_retirement import ColimaFence
from number_compiler.kernels._native_build import EXTENSION_FLAGS


def _ignore_wheel(*_args: object, **_kwargs: object) -> None:
    pass


def _outputs(root: Path) -> None:
    (root / "native").mkdir(parents=True)
    (root / "pure").mkdir()
    (root / "system.txt").write_text("Linux\n")
    (root / "architecture.txt").write_text("aarch64\n")
    (root / "python-version.txt").write_text("Python 3.12.0\n")
    for mode in ("native", "pure"):
        (root / mode / f"{mode}.whl").write_bytes(b"wheel")
        report = {
            "mode": mode,
            "extensions": {name: mode == "native" for name in sorted(EXTENSION_FLAGS)},
            "native_calls": 1 if mode == "native" else 0,
            "extension_suffix": ".cpython-312-aarch64-linux-gnu.so",
        }
        (root / f"{mode}-inventory.json").write_text(json.dumps(report))
        (root / f"{mode}-entry.json").write_text(
            json.dumps({"info": {"spatial.decimal-band": {"digits": [1, 2]}}})
        )


def test_output_validation_refuses_missing_and_mismatched_inventory(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = tmp_path / "outputs"
    _outputs(root)
    monkeypatch.setattr(smoke, "validate_wheel_contents", _ignore_wheel)
    names = smoke.validate_outputs(root, tmp_path, {}, "aarch64", "3.12")
    assert "native-inventory.json" in names and "pure/pure.whl" in names
    with pytest.raises(ValueError, match="Linux ABI"):
        smoke.validate_outputs(root, tmp_path, {}, "x86_64", "3.12")
    with pytest.raises(ValueError, match="Linux ABI"):
        smoke.validate_outputs(root, tmp_path, {}, "aarch64", "3.13")
    pure = root / "pure-inventory.json"
    original = pure.read_text()
    report = json.loads(original)
    report["extensions"][next(iter(EXTENSION_FLAGS))] = True
    pure.write_text(json.dumps(report))
    with pytest.raises(ValueError, match="inventory or dispatch"):
        smoke.validate_outputs(root, tmp_path, {}, "aarch64", "3.12")
    pure.write_text(original)
    (root / "pure-entry.json").write_text(
        json.dumps({"info": {"spatial.decimal-band": {"digits": [9]}}})
    )
    with pytest.raises(ValueError, match="Entry bands differ"):
        smoke.validate_outputs(root, tmp_path, {}, "aarch64", "3.12")
    (root / "pure-entry.json").unlink()
    with pytest.raises(ValueError):
        smoke.validate_outputs(root, tmp_path, {}, "aarch64", "3.12")


def test_wheelhouse_pins_tracked_lock_and_digest(tmp_path: Path) -> None:
    (tmp_path / "pyproject.toml").write_text(
        '[build-system]\nrequires = ["setuptools==84.2.1"]\n'
    )
    wheelhouse = tmp_path / "wheelhouse"
    wheelhouse.mkdir()
    wheel = wheelhouse / "setuptools-84.2.1-py3-none-any.whl"
    wheel.write_bytes(b"wheel")
    digest = hashlib.sha256(b"wheel").hexdigest()
    assert smoke.copy_wheelhouse(tmp_path, wheelhouse, digest, tmp_path / "copy") == {
        wheel.name: digest
    }
    with pytest.raises(ValueError, match="digest"):
        smoke.copy_wheelhouse(tmp_path, wheelhouse, "0" * 64, tmp_path / "wrong")
    wheel.unlink()
    wheel.symlink_to(tmp_path / "copy" / wheel.name)
    with pytest.raises(OSError):
        smoke.copy_wheelhouse(tmp_path, wheelhouse, digest, tmp_path / "link")


def test_image_requires_local_matching_digest(monkeypatch: pytest.MonkeyPatch) -> None:
    digest = "a" * 64
    image = "python:3.12-bookworm@sha256:" + digest
    identity = "sha256:" + "b" * 64

    def inspect_image(*_args: object, **_kwargs: object) -> str:
        return json.dumps(
            [{"Id": identity, "RepoDigests": ["python@sha256:" + digest]}]
        )

    monkeypatch.setattr(subprocess, "check_output", inspect_image)
    assert smoke.image_identity("colima", image) == identity
    with pytest.raises(ValueError, match="explicit"):
        smoke.image_identity("colima", "python:latest")
    with pytest.raises(ValueError, match="identity"):
        smoke.image_identity("colima", "python@sha256:" + "c" * 64)


def test_scratch_parent_refuses_links_and_nonprivate_directories(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    base = tmp_path.resolve()
    repo = base / "repo"
    repo.mkdir(mode=0o700)
    scratch = base / "scratch-parent"
    scratch.mkdir(mode=0o700)

    def durable_root(_repo: Path) -> Path:
        return base / "durable"

    def worktree_list(*_args: object) -> str:
        return f"worktree {repo}\n"

    monkeypatch.setattr(smoke, "durable_receipt_root", durable_root)
    monkeypatch.setattr(smoke, "_git", worktree_list)
    assert smoke.check_scratch_parent(scratch, repo) == scratch
    scratch.chmod(0o750)
    with pytest.raises(ValueError, match="mode 0700"):
        smoke.check_scratch_parent(scratch, repo)
    alias = base / "alias"
    alias.symlink_to(scratch, target_is_directory=True)
    with pytest.raises(ValueError, match="non-symlink"):
        smoke.check_scratch_parent(alias, repo)
    with pytest.raises(ValueError, match="overlaps"):
        smoke.check_scratch_parent(repo, repo)


@pytest.mark.parametrize(
    "case", ("count", "file-size", "total-size", "clone", "venv", "cache")
)
def test_output_budget_and_unexpected_directories_fail(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, case: str
) -> None:
    root = tmp_path / "outputs"
    _outputs(root)
    monkeypatch.setattr(smoke, "validate_wheel_contents", _ignore_wheel)
    if case == "count":
        for index in range(33):
            (root / "native" / f"extra-{index}.whl").touch()
    elif case == "file-size":
        with (root / "native" / "oversize.whl").open("wb") as stream:
            stream.truncate(64 * 1024**2 + 1)
    elif case == "total-size":
        for index in range(3):
            with (root / "native" / f"large-{index}.whl").open("wb") as stream:
                stream.truncate(44 * 1024**2)
    else:
        (root / case).mkdir()
    with pytest.raises(ValueError, match="budget|unexpected output directory"):
        smoke.validate_outputs(root, tmp_path, {}, "aarch64", "3.12")


def test_selected_snapshot_enforces_count_and_byte_budgets(tmp_path: Path) -> None:
    source, target = tmp_path / "source", tmp_path / "target"
    source.mkdir(mode=0o700)
    target.mkdir(mode=0o700)
    (source / "a").write_bytes(b"abc")
    (source / "b").write_bytes(b"def")
    with pytest.raises(ValueError):
        snapshot_selected(source, target, ("a", "b"), max_files=1)
    with pytest.raises(ValueError):
        snapshot_selected(source, target, ("a",), max_file_bytes=2)
    with pytest.raises(ValueError, match="total byte budget"):
        snapshot_selected(source, target, ("a", "b"), max_total_bytes=4)


def test_portable_provenance_redacts_ephemeral_paths() -> None:
    command = ("docker", "--cidfile", "/tmp/private/cid")
    promotion: dict[str, object] = {"command": list(command), "artifacts": []}
    tools = {
        "python": {
            "path": "/var/folders/private/python",
            "sha256": "a" * 64,
            "version": "Python 3.12",
        }
    }
    result = smoke.portable_provenance(
        promotion, command, Path("/tmp/lease"), "unix:///tmp/socket", tools
    )
    encoded = json.dumps(result)
    assert "/tmp" not in encoded and "/var/folders" not in encoded
    with pytest.raises(ValueError, match="command"):
        smoke.portable_provenance(
            promotion, ("different",), Path("/tmp/lease"), "unix:///tmp/socket", tools
        )


def test_confirmed_retirement_keeps_only_bounded_log(tmp_path: Path) -> None:
    scratch = tmp_path / "scratch"
    scratch.mkdir()
    for directory in ("source", "deps", "artifacts"):
        (scratch / directory).mkdir()
        (scratch / directory / "payload").write_text("discard")
    (scratch / "linux.log").write_text("failure")
    smoke.retire_confirmed_scratch(scratch)
    assert [path.name for path in scratch.iterdir()] == ["linux.log"]
    with (scratch / "linux.log").open("wb") as stream:
        stream.truncate(8 * 1024**2 + 1)
    smoke.retire_confirmed_scratch(scratch)
    assert not list(scratch.iterdir())


@pytest.mark.parametrize("failure", ("unretired", "clone-changed", "scratch-changed"))
def test_failed_guest_never_promotes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, failure: str
) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    scratch = tmp_path / "scratch"
    scratch.mkdir(mode=0o700)
    source: dict[str, str | bool] = {
        "git_commit": "a" * 40,
        "git_tree": "b" * 40,
        "git_object_format": "sha1",
        "git_dirty": False,
    }
    clone_reads = 0

    def read_source(path: Path, _revision: str) -> dict[str, str | bool]:
        nonlocal clone_reads
        if path.name == "source":
            clone_reads += 1
            if failure == "clone-changed" and clone_reads > 1:
                return {**source, "git_tree": "c" * 40}
        return source

    monkeypatch.setattr(smoke, "check_source", read_source)

    def checked_parent(path: Path, _repo: Path) -> Path:
        return path

    def checkers(*_args: object) -> dict[str, str]:
        return {"fixture": "a" * 64}

    def image(*_args: object) -> str:
        return "sha256:" + "c" * 64

    def tool(name: str) -> dict[str, str]:
        return {"path": name, "sha256": "d" * 64, "version": "test"}

    def lock(*_args: object) -> tuple[int, int]:
        return 1, 2

    def make_scratch(**_kwargs: object) -> str:
        return str(scratch)

    def wheelhouse(*_args: object) -> dict[str, str]:
        return {"wheel": "e" * 64}

    def ignore_command(*_args: object, **_kwargs: object) -> None:
        pass

    monkeypatch.setattr(smoke, "check_scratch_parent", checked_parent)
    monkeypatch.setattr(smoke, "checker_inventory", checkers)
    monkeypatch.setattr(smoke, "image_identity", image)
    monkeypatch.setattr(smoke, "tool_identity", tool)
    monkeypatch.setattr(smoke, "lock_identity", lock)
    monkeypatch.setattr(tempfile, "mkdtemp", make_scratch)
    monkeypatch.setattr(smoke, "copy_wheelhouse", wheelhouse)
    monkeypatch.setattr(smoke, "populate_offline_tools", ignore_command)
    monkeypatch.setattr(subprocess, "run", ignore_command)

    class Fence:
        endpoint = "test"
        daemon_id = "test"

        def argv(self, *_args: object, **_kwargs: object) -> tuple[str, ...]:
            return ("docker", "run")

    def prepare(*_args: object) -> Fence:
        return Fence()

    monkeypatch.setattr(ColimaFence, "prepare", prepare)

    def execute(*_args: object, **_kwargs: object) -> int:
        if failure == "unretired":
            raise RuntimeError("guest retirement unconfirmed")
        if failure == "scratch-changed":
            scratch.rename(tmp_path / "retired-scratch")
            scratch.mkdir(mode=0o700)
        return 0

    monkeypatch.setattr(smoke, "run_colima_turn", execute)

    def reject_promotion(*_args: object) -> None:
        pytest.fail("unretired guest promoted")

    monkeypatch.setattr(smoke, "AnchoredRun", reject_promotion)
    with pytest.raises(
        (RuntimeError, ValueError),
        match="retirement unconfirmed|source, checker, or lease changed|scratch directory or parent changed",
    ):
        smoke.run(
            repo,
            "a" * 40,
            tmp_path,
            "e" * 64,
            "image",
            tmp_path / "lease",
            "colima",
            tmp_path.resolve(),
            "aarch64",
            "3.12",
        )
    assert scratch.is_dir()
