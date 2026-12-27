"""Only independently verified failed-run wheel copies may be retired."""

import hashlib
import json
import os
import py_compile
import subprocess
import sys
import zipfile
from collections.abc import Callable
from pathlib import Path
from typing import cast

import pytest

from devtools.maintenance import installed_payload_retirement as retirement
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)
from tests.support.private_attributes import private_test_attribute


@pytest.fixture
def historical_install(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[Path, Path, Path]:
    root = tmp_path.resolve() / "repository"
    root.mkdir()
    subprocess.run(["git", "init", "-q", str(root)], check=True)
    (root / ".gitignore").write_text("/results/\n")
    (root / "pyproject.toml").write_text("[project]\nname='fixture'\n")
    subprocess.run(["git", "add", ".gitignore", "pyproject.toml"], cwd=root, check=True)
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
            "commit",
            "-qm",
            "source",
        ],
        cwd=root,
        check=True,
    )
    source = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=root, text=True
    ).strip()
    tree = subprocess.check_output(
        ["git", "rev-parse", "HEAD^{tree}"], cwd=root, text=True
    ).strip()
    (root / "later").write_text("later\n")
    subprocess.run(["git", "add", "later"], cwd=root, check=True)
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
            "commit",
            "-qm",
            "current",
        ],
        cwd=root,
        check=True,
    )
    run = root / "results/runs/20000101T000000Z-00000000000000000000000000000001"
    release = run / "package-pure/checks/package_release"
    environment = release / "installed/environment"
    target = (
        environment
        / f"lib/python{sys.version_info.major}.{sys.version_info.minor}/site-packages/number_compiler"
    )
    target.mkdir(parents=True)
    source_file = target / "__init__.py"
    source_file.write_text("value = 42\n")
    py_compile.compile(str(source_file), doraise=True)
    wheel = release / "fixture-py3-none-any.whl"
    with zipfile.ZipFile(wheel, "w") as archive:
        archive.writestr("number_compiler/__init__.py", source_file.read_bytes())
    (environment / "bin").mkdir()
    interpreter = environment / "bin/python"
    interpreter.symlink_to(Path(sys.executable).resolve())
    (environment / "pyvenv.cfg").write_text(
        f"include-system-site-packages = false\nversion = {sys.version_info.major}.{sys.version_info.minor}\n"
        f"executable = {Path(sys.executable).resolve()}\n"
    )
    identity = {"git_commit": source, "git_tree": tree, "git_dirty": False}
    run.joinpath("manifest.json").write_text(
        json.dumps(
            {
                "outcome": "failed",
                "source_root": str(root),
                "evidence_mode": "acceptance",
                "acceptance_verified": False,
                "cacheable": False,
                "reusable": False,
                "git_identity_unchanged": True,
                "git_source_before": identity,
                "git_source_after": identity,
                "command": ["test"],
                "tool_versions": {"python": sys.version},
                "limits": {},
                "finished_at": "2020-01-01T00:00:00Z",
            }
        )
    )
    run.joinpath("package-pure.json").write_text(
        json.dumps(
            {
                "outcome": "completed",
                "child_returncode": 0,
                "cleanup_confirmed": True,
                "command": ["package"],
            }
        )
    )
    release.joinpath("verification.json").write_text(
        json.dumps(
            {
                "wheel": wheel.name,
                "wheel_sha256": hashlib.sha256(wheel.read_bytes()).hexdigest(),
                "installed_python": str(interpreter),
                "smoke": {"installed_path": str(source_file)},
            }
        )
    )

    def inactive(_path: Path, **_options: object) -> tuple[str, ...]:
        return ()

    monkeypatch.setattr(retirement, "paths_in_use", inactive)
    return root, target, wheel


def test_historical_wheel_copy_retirement_and_missing_current_artifact(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, target, wheel = historical_install
    receipt, completion = tmp_path / "receipt.json", tmp_path / "done.json"
    data = retirement.plan(root, target, receipt)
    assert data["valid_acceptance"] is False and data["bytecodes"] == 1
    assert receipt.stat().st_mode & 0o222 == 0
    result = retirement.apply(root, receipt, completion)
    assert (
        result["valid_acceptance"] is False and not target.exists() and wheel.is_file()
    )
    assert (
        json.loads(completion.read_text())["review_sha256"]
        == hashlib.sha256(receipt.read_bytes()).hexdigest()
    )
    pinned = subprocess.check_output(
        ["git", "rev-parse", str(data["source_pin"])], cwd=root, text=True
    ).strip()
    source = data["source"]
    assert isinstance(source, dict)
    assert pinned == source["git_commit"]
    with pytest.raises((ValueError, FileNotFoundError)):
        retirement.snapshot(root, target)


@pytest.mark.parametrize(
    "mutation",
    (
        "extra",
        "changed",
        "missing_wheel",
        "missing_interpreter",
        "missing_original",
        "invalid_bytecode",
        "linked_original",
        "empty_directory",
        "wrong_environment",
        "verification_mismatch",
        "current",
        "accepted",
        "active",
        "cross_reference",
        "dangling_receipt",
    ),
)
def test_refuse_unknown_modified_current_or_referenced_artifacts(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    mutation: str,
) -> None:
    root, target, wheel = historical_install
    run = next((root / "results/runs").iterdir())
    if mutation == "extra":
        (target / "notes.txt").write_text("original")
    elif mutation == "changed":
        (target / "__init__.py").write_text("changed")
    elif mutation == "missing_wheel":
        wheel.unlink()
    elif mutation == "missing_interpreter":
        (target.parents[3] / "bin/python").unlink()
    elif mutation == "missing_original":
        (target / "__init__.py").unlink()
    elif mutation == "invalid_bytecode":
        next((target / "__pycache__").glob("*.pyc")).write_bytes(b"not bytecode")
    elif mutation == "linked_original":
        (target / "extra").symlink_to(target / "__init__.py")
    elif mutation == "empty_directory":
        (target / "untracked_empty").mkdir()
    elif mutation == "wrong_environment":
        (target.parents[3] / "pyvenv.cfg").write_text("executable = /missing\n")
    elif mutation == "verification_mismatch":
        path = wheel.parent / "verification.json"
        data = json.loads(path.read_text())
        data["wheel_sha256"] = "0" * 64
        path.write_text(json.dumps(data))
    elif mutation in {"current", "accepted"}:
        path = run / "manifest.json"
        data = json.loads(path.read_text())
        if mutation == "current":
            current = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=root, text=True
            ).strip()
            data["git_source_before"]["git_commit"] = current
            data["git_source_after"]["git_commit"] = current
        else:
            data["acceptance_verified"] = True
        path.write_text(json.dumps(data))
    elif mutation == "active":

        def active(_path: Path, **_options: object) -> tuple[str, ...]:
            return ("runs/" + run.name + "/package-pure/live",)

        monkeypatch.setattr(
            retirement,
            "paths_in_use",
            active,
        )
    elif mutation == "dangling_receipt":
        other = root / "results/runs/another"
        other.mkdir()
        (other / "manifest.json").symlink_to(run / "missing")
    else:
        other = root / "results/runs/another"
        other.mkdir()
        (other / "dependency.json").write_text(json.dumps({"run": run.name}))
    with pytest.raises((ValueError, FileNotFoundError)):
        retirement.plan(root, target, tmp_path / "receipt.json")
    assert target.is_dir() and not (tmp_path / "receipt.json").exists()


def test_review_rechecks_target_and_receipt_before_removal(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, target, _wheel = historical_install
    receipt = tmp_path / "receipt.json"
    retirement.plan(root, target, receipt)
    (target / "new-original").write_text("do not delete")
    with pytest.raises(ValueError):
        retirement.apply(root, receipt, tmp_path / "done.json")
    assert (target / "new-original").read_text() == "do not delete"
    assert not (tmp_path / "done.json").exists()


def test_active_run_lock_prevents_retirement(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    import fcntl

    root, target, _wheel = historical_install
    receipt = tmp_path / "receipt.json"
    retirement.plan(root, target, receipt)
    run = next((root / "results/runs").iterdir())
    fd = os.open(run, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with pytest.raises(BlockingIOError):
            retirement.apply(root, receipt, tmp_path / "done.json")
        assert target.is_dir()
    finally:
        os.close(fd)


def test_tampered_review_cannot_authorize_retirement(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, target, _wheel = historical_install
    receipt = tmp_path / "receipt.json"
    retirement.plan(root, target, receipt)
    data = json.loads(receipt.read_text())
    data["valid_acceptance"] = True
    receipt.chmod(0o600)
    receipt.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="stale"):
        retirement.apply(root, receipt, tmp_path / "done.json")
    assert target.is_dir()


@pytest.mark.parametrize("outcome", ["timeout", "measurement_failed"])
def test_only_terminal_failure_directory_log_is_historical_reference(
    outcome: str,
    historical_install: tuple[Path, Path, Path],
) -> None:
    root, target, _wheel = historical_install
    run = next((root / "results/runs").iterdir())
    other = root / "results/runs/other"
    other.mkdir()
    log = other / "python.log"
    log.write_text(f"package-pure: completed\nall: {outcome}\n{run}\n")
    record = retirement.snapshot(root, target)
    dependencies = record["dependencies"]
    assert isinstance(dependencies, list)
    assert {
        "path": log.relative_to(root / "results").as_posix(),
        "sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
        "relation": "terminal_failure_run_directory",
    } in dependencies
    for content in (
        f"all: timeout\n{run}\nextra\n",
        f"all: passed\n{run}\n",
        f"{target}\nall: timeout\n{run}\n",
        f"{run}\nall: timeout\n{run}\n",
    ):
        log.write_text(content)
        with pytest.raises(ValueError, match="another receipt references"):
            retirement.snapshot(root, target)


def test_completion_create_failure_precedes_any_payload_unlink(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    root, target, _wheel = historical_install
    receipt = tmp_path / "receipt.json"
    completion = tmp_path / "done.json"
    retirement.plan(root, target, receipt)
    original_open = os.open

    def open_file(
        path: os.PathLike[str] | str | bytes,
        flags: int,
        mode: int = 0o777,
        *,
        dir_fd: int | None = None,
    ) -> int:
        if os.fsdecode(path) == str(completion.resolve()):
            raise PermissionError("completion denied")
        return original_open(path, flags, mode, dir_fd=dir_fd)

    monkeypatch.setattr(os, "open", open_file)
    with pytest.raises(PermissionError, match="completion denied"):
        retirement.apply(root, receipt, completion)
    assert (target / "__init__.py").is_file()
    assert not completion.exists()


def test_receipt_walk_failure_is_not_ignored(
    historical_install: tuple[Path, Path, Path], monkeypatch: pytest.MonkeyPatch
) -> None:
    root, target, _wheel = historical_install
    run = next((root / "results/runs").iterdir())

    def walk(
        *_args: object, **kwargs: object
    ) -> list[tuple[str, list[str], list[str]]]:
        onerror = kwargs["onerror"]
        assert callable(onerror)
        onerror(PermissionError("unreadable receipts"))
        return []

    monkeypatch.setattr(os, "walk", walk)
    with pytest.raises(PermissionError, match="unreadable receipts"):
        inspect = cast(
            Callable[[Path, Path, Path], list[dict[str, object]]],
            private_test_attribute(retirement, "_receipt_dependencies"),
        )
        inspect(root / "results", run, target)


def test_unrelated_unavailable_link_is_bound_and_change_is_stale(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, target, _wheel = historical_install
    other = root / "results/runs/another"
    other.mkdir()
    link = other / "manifest.json"
    link.symlink_to(tmp_path / "unavailable-a")
    receipt = tmp_path / "receipt.json"
    data = retirement.plan(root, target, receipt)
    dependencies = data["dependencies"]
    assert is_object_list_instance(dependencies)
    matches = [
        row
        for item in dependencies
        if (row := string_keyed_mapping(item)) is not None
        and row.get("relation") == "unavailable_symlink"
    ]
    assert len(matches) == 1
    assert matches[0]["link_text"] == str(tmp_path / "unavailable-a")
    assert isinstance(matches[0]["lstat"], dict)
    link.unlink()
    link.symlink_to(tmp_path / "unavailable-b")
    with pytest.raises(ValueError, match="stale"):
        retirement.apply(root, receipt, tmp_path / "done.json")
    assert target.is_dir() and link.is_symlink()


def test_timing_source_keeps_exact_run_inputs_without_authorizing_artifact(
    historical_install: tuple[Path, Path, Path],
) -> None:
    root, target, _wheel = historical_install
    run = next((root / "results/runs").iterdir())
    other = root / "results/runs/other"
    other.mkdir()
    manifest = json.loads((run / "manifest.json").read_text())
    source = {
        "path": str(run),
        "commit": manifest["git_source_before"]["git_commit"],
        "nodes": 2,
    }
    schedule = other / "schedule.json"
    schedule.write_text(json.dumps({"timing_sources": [source]}))
    evidence = retirement.snapshot(root, target)
    dependencies = evidence["dependencies"]
    assert is_object_list_instance(dependencies)
    assert any(
        (row := string_keyed_mapping(item)) is not None
        and row.get("relation") == "timing_source_run_directory"
        for item in dependencies
    )
    assert any(
        (row := string_keyed_mapping(item)) is not None
        and row.get("relation") == "retained_timing_input"
        and isinstance(path := row.get("path"), str)
        and path.endswith("manifest.json")
        for item in dependencies
    )
    schedule.write_text(json.dumps({"timing_sources": [source], "other": str(target)}))
    with pytest.raises(ValueError, match="another receipt references"):
        retirement.snapshot(root, target)
    assert target.is_dir()


def test_external_directory_requires_explicit_reconciliation(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, target, _wheel = historical_install
    other = root / "results/runs/other"
    other.mkdir()
    external = tmp_path / "external"
    external.mkdir()
    (external / "not_scanned.json").write_text(str(target))
    link = other / "external"
    link.symlink_to(external, target_is_directory=True)
    receipt = tmp_path / "receipt.json"
    data = retirement.plan(root, target, receipt)
    dependencies = data["dependencies"]
    assert is_object_list_instance(dependencies)
    found = [
        row
        for item in dependencies
        if (row := string_keyed_mapping(item)) is not None
        and row.get("relation") == "unscanned_external_directory"
    ]
    assert len(found) == 1 and found[0]["link_text"] == str(external)
    assert isinstance(found[0]["lstat"], dict)
    with pytest.raises(ValueError, match="reconciliation acknowledgement"):
        retirement.apply(root, receipt, tmp_path / "done.json")
    assert target.is_dir() and not (tmp_path / "done.json").exists()
    completion = retirement.apply(
        root, receipt, tmp_path / "done.json", acknowledge_external=True
    )
    assert completion["external_reconciliation_acknowledged"] is True
    assert not target.exists() and (external / "not_scanned.json").is_file()


def test_standalone_maintenance_plan_then_apply(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    root, target, wheel = historical_install
    receipt, done = tmp_path / "review.json", tmp_path / "done.json"
    monkeypatch.setattr(retirement, "repository_root", lambda: root)
    monkeypatch.setattr(
        sys, "argv", ["retirement", "--plan", str(target), "--receipt", str(receipt)]
    )
    assert retirement.main() == 0 and target.is_dir()
    monkeypatch.setattr(
        sys, "argv", ["retirement", "--apply", str(receipt), "--completion", str(done)]
    )
    assert retirement.main() == 0 and not target.exists() and wheel.is_file()


def test_real_inspection_excludes_only_own_lease(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from devtools.maintenance import process_usage

    def fixture_process_ids() -> set[int]:
        return {os.getpid()}

    monkeypatch.setattr(process_usage, "_owned_pids", fixture_process_ids)

    root, target, wheel = historical_install
    monkeypatch.setattr(retirement, "paths_in_use", process_usage.paths_in_use)
    receipt, completion = tmp_path / "review.json", tmp_path / "done.json"
    retirement.plan(root, target, receipt)
    run = target.parents[8]
    duplicate = os.open(run, os.O_RDONLY | os.O_DIRECTORY)
    try:
        with pytest.raises(ValueError, match="live process"):
            retirement.apply(root, receipt, completion)
    finally:
        os.close(duplicate)
    assert target.exists() and not completion.exists()
    retirement.apply(root, receipt, completion)
    assert not target.exists() and wheel.exists()
