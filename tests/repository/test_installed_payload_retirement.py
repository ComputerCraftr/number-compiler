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
    (root / "pyproject.toml").write_text(
        "[project]\nname='fixture'\n[build-system]\n"
        "requires=['setuptools==9.7']\nbuild-backend='setuptools.build_meta'\n"
    )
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
                "tool_versions": {
                    "python": sys.version,
                    "pip": "3.2",
                    "setuptools": "9.7",
                },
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


def test_pip_retirement_binds_completed_review_and_bundled_wheel(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    import base64

    tmp_path = tmp_path.resolve()
    root, package, wheel = historical_install
    environment = package.parents[3]
    version = f"python{sys.version_info.major}.{sys.version_info.minor}"
    interpreter = tmp_path / "pinned" / "bin" / version
    interpreter.parent.mkdir(parents=True)
    interpreter.write_bytes(b"pinned interpreter")
    (environment / "bin/python").unlink()
    (environment / "bin/python").symlink_to(interpreter)
    (environment / "pyvenv.cfg").write_text(
        f"include-system-site-packages = false\nversion = {sys.version_info.major}.{sys.version_info.minor}\nexecutable = {interpreter}\n"
    )
    pip = package.parent / "pip"
    pip.mkdir()
    source = pip / "__init__.py"
    source.write_text("value = 1\n")
    compiled = py_compile.compile(
        str(source),
        doraise=True,
        invalidation_mode=py_compile.PycInvalidationMode.TIMESTAMP,
    )
    assert compiled is not None
    bytecode = Path(compiled)
    bundled = (
        interpreter.parent.parent
        / "lib"
        / version
        / "ensurepip/_bundled/pip-1.0-py3-none-any.whl"
    )
    bundled.parent.mkdir(parents=True)
    with zipfile.ZipFile(bundled, "w") as archive:
        archive.writestr("pip/__init__.py", source.read_bytes())
    dist = package.parent / "pip-1.0.dist-info"
    dist.mkdir()
    digest = (
        base64.urlsafe_b64encode(hashlib.sha256(source.read_bytes()).digest())
        .decode()
        .rstrip("=")
    )
    record = dist / "RECORD"
    record.write_text(
        f"pip/__init__.py,sha256={digest},{source.stat().st_size}\n{bytecode.relative_to(package.parent).as_posix()},,\n"
    )
    review, completion = tmp_path / "prior.json", tmp_path / "prior.complete.json"
    old = retirement.plan(root, package, review)
    retirement.apply(root, review, completion)
    index = tmp_path / "index.json"
    identity = string_keyed_mapping(old["source"])
    assert identity is not None
    index.write_text(
        json.dumps(
            {
                "valid_acceptance": False,
                "retirements": [
                    {
                        "receipt": review.name,
                        "target": old["target"],
                        "review": hashlib.sha256(review.read_bytes()).hexdigest(),
                        "completion": hashlib.sha256(
                            completion.read_bytes()
                        ).hexdigest(),
                        "wheel": old["wheel_sha256"],
                        "commit": identity["git_commit"],
                        "receipt_replay": True,
                    }
                ],
            }
        )
    )
    index.chmod(0o400)
    new_review, new_completion = tmp_path / "pip.json", tmp_path / "pip.complete.json"
    inputs = {
        "prior_review": review,
        "prior_completion": completion,
        "prior_index": index,
    }
    original_index = index.read_text()
    index.chmod(0o600)
    index.write_text(
        original_index.replace('"receipt_replay": true', '"receipt_replay": false')
    )
    index.chmod(0o400)
    with pytest.raises(ValueError, match="index"):
        retirement.plan(root, pip, new_review, **inputs)
    index.chmod(0o600)
    index.write_text(original_index)
    index.chmod(0o400)
    original_record = record.read_text()
    record.write_text(original_record.replace("sha256=", "sha256=bad"))
    with pytest.raises(ValueError, match="RECORD"):
        retirement.plan(root, pip, new_review, **inputs)
    record.write_text(original_record)
    (pip / "unexpected").write_text("unique")
    with pytest.raises(ValueError, match="RECORD"):
        retirement.plan(root, pip, new_review, **inputs)
    (pip / "unexpected").unlink()
    proposal = retirement.plan(root, pip, new_review, **inputs)
    assert proposal["kind"] == "historical-installed-pip-retirement"
    original_time = source.stat().st_mtime_ns
    source.write_text("tampered\n")
    with pytest.raises(ValueError):
        retirement.apply(root, new_review, new_completion)
    source.write_text("value = 1\n")
    new_review = tmp_path / "pip-revalidated.json"
    stale_time = original_time + 2_000_000_000
    os.utime(source, ns=(stale_time, stale_time))
    with pytest.raises(ValueError, match="unverifiable bytecode"):
        retirement.plan(root, pip, new_review, **inputs)
    os.utime(source, ns=(original_time, original_time))
    retirement.plan(root, pip, new_review, **inputs)
    retirement.apply(root, new_review, new_completion)
    assert not pip.exists()
    assert record.is_file() and wheel.is_file() and interpreter.is_file()
    assert review.is_file() and completion.is_file() and index.is_file()


def test_child_failure_requires_matching_nonreusable_manifest_step(
    historical_install: tuple[Path, Path, Path],
) -> None:
    root, target, _wheel = historical_install
    run = next((root / "results/runs").iterdir())
    manifest_path = run / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    step = {
        "name": "all",
        "outcome": "child_failed",
        "process_outcome": "child_failed",
        "child_returncode": 1,
        "cleanup_confirmed": True,
    }
    manifest["steps"] = [step]
    manifest_path.write_text(json.dumps(manifest))
    other = root / "results/runs/other"
    other.mkdir()
    log = other / "python.log"
    log.write_text(f"package: completed\nall: child_failed\n{run}\n")
    result = retirement.snapshot(root, target)
    assert any(
        row.get("relation") == "terminal_failure_run_directory"
        for row in cast(list[dict[str, object]], result["dependencies"])
    )
    for field, value in (
        ("name", "package"),
        ("outcome", "completed"),
        ("process_outcome", "completed"),
        ("child_returncode", 0),
        ("child_returncode", True),
        ("cleanup_confirmed", False),
    ):
        bad = dict(step)
        bad[field] = value
        manifest["steps"] = [bad]
        manifest_path.write_text(json.dumps(manifest))
        with pytest.raises(ValueError, match="another receipt references"):
            retirement.snapshot(root, target)
    manifest["steps"] = [step]
    manifest_path.write_text(json.dumps(manifest))
    for content in (
        f"all: child_failed\n{run}\nextra\n",
        f"{target}\nall: child_failed\n{run}\n",
        f"{run}\nall: child_failed\n{run}\n",
    ):
        log.write_text(content)
        with pytest.raises(ValueError, match="another receipt references"):
            retirement.snapshot(root, target)


def test_timing_requests_retain_inputs_and_reject_other_references(
    historical_install: tuple[Path, Path, Path],
) -> None:
    root, target, _wheel = historical_install
    run = next((root / "results/runs").iterdir())
    other = root / "results/runs/other"
    other.mkdir()
    request = other / "all-request.json"
    payload: dict[str, object] = {
        "suite": "all",
        "selectors": ["tests"],
        "mark": "not explicit_exhaustive",
        "workers": 8,
        "timings": [str(run)],
        "scratch": "/tmp/scratch",
    }
    request.write_text(json.dumps(payload))
    result = retirement.snapshot(root, target)
    assert any(
        row.get("relation") == "retained_timing_input"
        and row.get("path") == f"runs/{run.name}/manifest.json"
        for row in cast(list[dict[str, object]], result["dependencies"])
    )
    for key, value in (("timings", str(run)), ("suite", "native"), ("selectors", [0])):
        bad = dict(payload)
        bad[key] = value
        request.write_text(json.dumps(bad))
        with pytest.raises(ValueError, match="another receipt references"):
            retirement.snapshot(root, target)
    request.unlink()
    manifest = other / "manifest.json"
    command = [
        "python",
        "-m",
        "devtools.checks.release",
        "--timings",
        str(run.relative_to(root)),
    ]
    manifest.write_text(json.dumps({"cwd": str(root), "command": command}))
    retirement.snapshot(root, target)
    original = json.loads((run / "manifest.json").read_text())
    source = {
        "path": str(run),
        "commit": original["git_source_before"]["git_commit"],
        "nodes": 3,
    }
    detail = {"timing_sources": [source]}
    steps = [{"name": "all-evidence", "detail": detail}]
    record = {"cwd": str(root), "command": command, "steps": steps}
    summary = other / "summary.json"
    summary.write_text(json.dumps(detail))
    manifest.write_text(json.dumps(record))
    retirement.snapshot(root, target)
    for invalid in (
        dict(record, other=str(run)),
        dict(record, steps=[{"name": "other", "detail": detail}]),
        dict(
            record,
            steps=[
                {
                    "name": "all-evidence",
                    "detail": {"timing_sources": [dict(source, commit="invalid")]},
                }
            ],
        ),
    ):
        manifest.write_text(json.dumps(invalid))
        with pytest.raises(ValueError, match="another receipt references"):
            retirement.snapshot(root, target)
    for command_case in (
        {"cwd": str(root), "command": ["python", str(run)]},
        {"cwd": str(root), "command": ["python", "--other", str(run)]},
        {"cwd": str(root), "command": ["python", "--timings", str(target)]},
    ):
        manifest.write_text(json.dumps(command_case))
        with pytest.raises(ValueError, match="another receipt references"):
            retirement.snapshot(root, target)


def test_standalone_failed_wheel_receipts_and_refusals(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from devtools.maintenance import standalone_wheel_retirement as standalone

    root, installed, _ = historical_install
    run = installed.parents[8]
    manifest = json.loads((run / "manifest.json").read_text())
    source = manifest["git_source_before"]
    subprocess.run(
        [
            "git",
            "update-ref",
            "refs/retention/source/" + source["git_commit"],
            source["git_commit"],
        ],
        cwd=root,
        check=True,
    )
    release = run / "package/checks/package_release"
    release.mkdir(parents=True)
    wheel = release / "number_compiler-1-py3-none-any.whl"
    wheel.write_bytes(b"distinct generated wheel")
    (release / "verification.json").write_text(
        json.dumps(
            {
                "wheel": wheel.name,
                "wheel_sha256": hashlib.sha256(wheel.read_bytes()).hexdigest(),
            }
        )
    )
    (run / "package.json").write_text(
        json.dumps(
            {
                "outcome": "completed",
                "child_returncode": 0,
                "cleanup_confirmed": True,
                "git_source_before": source,
                "git_source_after": source,
            }
        )
    )
    pin = "refs/retention/source/" + source["git_commit"]
    subprocess.run(["git", "update-ref", "-d", pin], cwd=root, check=True)
    with pytest.raises(subprocess.CalledProcessError):
        standalone.snapshot(root, wheel)
    subprocess.run(
        ["git", "update-ref", pin, source["git_commit"]], cwd=root, check=True
    )
    verification = release / "verification.json"
    original_receipt = verification.read_text()
    verification.write_text(json.dumps({"wheel": wheel.name, "wheel_sha256": "0" * 64}))
    with pytest.raises(ValueError, match="verification receipt"):
        standalone.snapshot(root, wheel)
    verification.write_text(original_receipt)
    elsewhere = root / "results/runs/20000101T000000Z-00000000000000000000000000000002"
    elsewhere.mkdir(parents=True)
    reference = elsewhere / "other.json"
    reference.write_text(json.dumps({"wheel": str(wheel)}))
    with pytest.raises(ValueError, match="references"):
        standalone.snapshot(root, wheel)
    reference.unlink()
    elsewhere.rmdir()
    review = tmp_path / "review.json"
    monkeypatch.setattr(retirement, "repository_root", lambda: root)
    monkeypatch.setattr(
        sys, "argv", ["retire", "--plan", str(wheel), "--receipt", str(review)]
    )
    assert retirement.main() == 0
    result = retirement.read_receipt(review)
    assert result["valid_acceptance"] is False
    assert result["fresh_validation_required"] is True
    original = wheel.read_bytes()
    wheel.write_bytes(b"tampered")
    with pytest.raises(ValueError):
        standalone.apply(
            root, review, tmp_path / "bad.json", acknowledge_external=False
        )
    wheel.write_bytes(original)

    def active(*_args: object, **_kwargs: object) -> tuple[str, ...]:
        return ("runs/" + run.name,)

    monkeypatch.setattr(retirement, "inspect_paths_in_use", active)
    with pytest.raises(ValueError, match="live process"):
        standalone.apply(
            root, review, tmp_path / "busy.json", acknowledge_external=False
        )

    def inactive(*_args: object, **_kwargs: object) -> tuple[str, ...]:
        return ()

    monkeypatch.setattr(retirement, "inspect_paths_in_use", inactive)
    standalone.apply(root, review, tmp_path / "done.json", acknowledge_external=False)
    assert not wheel.exists()
    assert (release / "verification.json").is_file()
