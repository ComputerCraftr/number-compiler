"""Exercise full-lane selection, receipt ownership and cross-lane proof binding."""

from __future__ import annotations

import json
import shutil
import sys
import zipfile
from argparse import Namespace
from collections.abc import Generator
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path

import pytest

from devtools.checks import release
from devtools.checks import release_lane_evidence as lanes
from devtools.checks.installed_distribution import wheel_file_identity
from devtools.checks.pytest_commands import RELEASE_MARK
from devtools.checks.release_export_catalog import release_exports
from devtools.checks.validation_policy import evidence_limits
from devtools.git_source import git_source
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import is_object_list
from tests.support.git_repositories import commit_fixture, git

_EXPORTS = tuple(
    (item.name, item.package_path, f"payload-{index}".encode())
    for index, item in enumerate(release_exports())
)


def test_full_python_worker_receipt_binds_request_and_allows_host_cap() -> None:
    request = {
        "suite": "all",
        "selectors": ["tests"],
        "mark": RELEASE_MARK,
        "workers": 12,
    }
    lanes._validate_python_worker_plan(12, request, {"workers": 8})
    with pytest.raises(ValueError, match="worker request"):
        lanes._validate_python_worker_plan(
            12, {**request, "selectors": ["tests/partial"]}, {"workers": 8}
        )
    with pytest.raises(ValueError, match="worker request"):
        lanes._validate_python_worker_plan(12, request, {"workers": 13})


def _committed_repository(root: Path) -> None:
    (root / ".gitignore").write_text("/results/\n")
    (root / "pyproject.toml").write_text('[project]\nversion="0.0.0"\n')
    source = root / "src" / "number_compiler"
    source.mkdir(parents=True)
    (source / "__init__.py").write_text("\n")
    commit_fixture(root)


def _wheel(path: Path, *, stale: bool = False) -> dict[str, object]:
    path.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(path, "w") as archive:
        for _name, package_path, payload in _EXPORTS:
            value = b"old-proof" if stale else payload
            archive.writestr(f"number_compiler/{package_path}", value)
    identity = list(wheel_file_identity(path))
    digest = sha256(path.read_bytes()).hexdigest()
    verification = {
        "wheel": path.name,
        "wheel_sha256": digest,
        "wheel_file_identity": identity,
    }
    (path.parent / "verification.json").write_text(json.dumps(verification))
    return {
        "path": path.relative_to(path.parents[1]).as_posix(),
        "sha256": digest,
        "extensions": ["native"] if "native" in path.name else [],
        "file_identity": identity,
    }


def _fake_validation(directory: Path, repository: Path, lane: str) -> dict[str, object]:
    source = git_source(repository).as_dict()
    marker = directory / f"{lane}-marker.json"
    marker.write_text(json.dumps({"lane": lane}))
    artifacts = [lanes._artifact_record(directory, marker)]
    result: dict[str, object] = {
        "scope": "full",
        "source": source,
        "artifacts": artifacts,
    }
    if lane == "python":
        native = _wheel(directory / "package-native" / "native.whl")
        pure = _wheel(directory / "package-pure" / "pure.whl")
        wheels = {"native": native, "pure": pure}
        for value in (native, pure):
            artifacts.append(
                lanes._artifact_record(directory, directory / str(value["path"]))
            )
            artifact_path = directory / str(value["path"])
            artifacts.append(
                lanes._artifact_record(
                    directory, artifact_path.parent / "verification.json"
                )
            )
        result["wheels"] = wheels
    else:
        rows: list[dict[str, object]] = []
        for index, (name, package_path, payload) in enumerate(_EXPORTS):
            export_path = directory / f"{name}-native-export" / f"export-{index}.json"
            export_path.parent.mkdir()
            export_path.write_bytes(payload)
            artifacts.append(lanes._artifact_record(directory, export_path))
            rows.append(
                {
                    "name": name,
                    "package_path": package_path,
                    "path": export_path.relative_to(directory).as_posix(),
                    "sha256": sha256(payload).hexdigest(),
                }
            )
        result["exports"] = rows
    return result


def _receipt(
    root: Path,
    lane: str,
    monkeypatch: pytest.MonkeyPatch,
    *,
    python_version: str | None = None,
    stale_wheel: str | None = None,
) -> Path:
    def python_validation(
        directory: Path, repository: Path, _manifest: object
    ) -> dict[str, object]:
        result = _fake_validation(directory, repository, "python")
        if stale_wheel is not None:
            # Rebuild one tested wheel with an obsolete proof payload before sealing.
            wheel_path = directory / f"package-{stale_wheel}" / f"{stale_wheel}.whl"
            wheel_path.unlink()
            raw_wheels = result["wheels"]
            assert isinstance(raw_wheels, dict)
            raw_wheel = _wheel(wheel_path, stale=True)
            result["wheels"][stale_wheel] = raw_wheel
            artifact_rows = result["artifacts"]
            assert isinstance(artifact_rows, list)
            artifact_rows[:] = [
                row
                for row in artifact_rows
                if not (
                    isinstance(row, dict)
                    and type(row.get("path")) is str
                    and row["path"].startswith(f"package-{stale_wheel}/")
                )
            ]
            artifact_rows.extend(
                (
                    lanes._artifact_record(directory, wheel_path),
                    lanes._artifact_record(
                        directory, wheel_path.parent / "verification.json"
                    ),
                )
            )
        return result

    monkeypatch.setattr(lanes, "_validate_python", python_validation)
    monkeypatch.setattr(
        lanes,
        "_validate_proofs",
        lambda directory, repository, _manifest: _fake_validation(
            directory, repository, "proofs"
        ),
    )
    directory = root / "results" / "runs" / f"receipt-{lane}"
    with EvidenceRun(
        root=root,
        output_dir=directory,
        limits=evidence_limits(),
        evidence_mode="acceptance",
    ) as run:
        if python_version is not None:
            versions = run.manifest["tool_versions"]
            assert isinstance(versions, dict)
            versions["python"] = python_version
            run.record({"name": "fixture-toolchain-adjustment"})
        lanes.record_lane_contract(
            run,
            lane,
            details={
                "scope": "full",
                "policy_inputs": {"limits": evidence_limits()},
            },
        )
    run.mark_acceptance_complete()
    lanes.issue_lane_origin(root, directory, lane)
    return directory


def test_python_lane_selects_full_quality_native_and_release_tests(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _committed_repository(tmp_path)
    calls: list[str] = []

    def quality(*_args: object, acceptance: bool, workers: int | None) -> bool:
        assert acceptance and workers == 8
        calls.append("quality")
        return True

    @contextmanager
    def native(
        *_args: object, enabled: bool, installed_pair: bool
    ) -> Generator[bool, None, None]:
        assert enabled and installed_pair
        calls.append("native-pair")
        yield True

    def pytest_lane(
        _run: EvidenceRun,
        suite: str,
        selectors: tuple[str, ...],
        *,
        acceptance: bool,
        workers: int | None,
        **_kwargs: object,
    ) -> bool:
        assert (suite, selectors, acceptance, workers) == ("all", (), True, 8)
        calls.append("pytest-all")
        return True

    monkeypatch.setattr(release, "quality", quality)
    monkeypatch.setattr(release, "acceptance_native", native)
    monkeypatch.setattr(release, "pytest_suite", pytest_lane)
    options = Namespace(
        output_dir=tmp_path.parent / f"{tmp_path.name}-evidence",
        comma_stage=None,
        suite="python",
        workers=8,
        isabelle="isabelle",
        select=(),
        profile=False,
        unit_only=False,
        timings=(),
        session=(),
        python_receipt=None,
        proof_receipt=None,
    )

    status, run = release._run(tmp_path, tmp_path, options, True)

    assert status == 0
    assert calls == ["quality", "native-pair", "pytest-all"]
    steps = run.manifest["steps"]
    assert is_object_list(steps)
    assert any(
        isinstance(step, dict)
        and step.get("name") == lanes.LANE_CONTRACT_STEP
        and step.get("lane") == "python"
        and step.get("scope") == "full"
        for step in steps
    )


def test_receipt_requires_runner_issued_origin_and_exact_manifest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _committed_repository(tmp_path)
    receipt = _receipt(tmp_path, "python", monkeypatch)
    admitted = lanes._load_receipt(receipt, tmp_path, "python")
    assert admitted.directory == receipt

    copied = tmp_path / "results" / "runs" / "copied-receipt"
    shutil.copytree(receipt, copied)
    origin_store = tmp_path / "results" / "lane-origins"
    shutil.copy2(
        origin_store / f"{receipt.name}.json", origin_store / f"{copied.name}.json"
    )
    with pytest.raises(ValueError, match="origin"):
        lanes._load_receipt(copied, tmp_path, "python")
    (origin_store / f"{copied.name}.json").unlink()

    manifest_path = receipt / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    manifest["command"] = ["synthesized"]
    manifest_path.write_text(json.dumps(manifest))
    with pytest.raises(ValueError, match="origin"):
        lanes._load_receipt(receipt, tmp_path, "python")


@pytest.mark.parametrize("lane_order", (("python", "proofs"), ("proofs", "python")))
def test_join_accepts_matching_full_receipts_in_either_order(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    lane_order: tuple[str, str],
) -> None:
    _committed_repository(tmp_path)
    receipts = {lane: _receipt(tmp_path, lane, monkeypatch) for lane in lane_order}
    with EvidenceRun(root=tmp_path, output_dir=tmp_path / "results/runs/join") as run:
        joined = lanes.join_release_lanes(
            run, tmp_path, receipts["python"], receipts["proofs"]
        )
    assert joined["outcome"] == "joined"
    assert joined["source"] == run.manifest["git_source_before"]


@pytest.mark.parametrize("wheel_kind", ("native", "pure"))
def test_join_rejects_stale_proof_bytes_in_either_tested_wheel(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, wheel_kind: str
) -> None:
    _committed_repository(tmp_path)
    python = _receipt(tmp_path, "python", monkeypatch, stale_wheel=wheel_kind)
    proof = _receipt(tmp_path, "proofs", monkeypatch)
    with EvidenceRun(root=tmp_path, output_dir=tmp_path / "results/runs/join") as run:
        with pytest.raises(ValueError, match="proof bytes differ"):
            lanes.join_release_lanes(run, tmp_path, python, proof)


@pytest.mark.parametrize("wheel_kind", ("native", "pure"))
def test_join_rejects_wheel_replacement_even_when_bytes_are_identical(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, wheel_kind: str
) -> None:
    _committed_repository(tmp_path)
    python = _receipt(tmp_path, "python", monkeypatch)
    proof = _receipt(tmp_path, "proofs", monkeypatch)
    wheel_path = python / f"package-{wheel_kind}" / f"{wheel_kind}.whl"
    replacement = wheel_path.with_suffix(".replacement")
    replacement.write_bytes(wheel_path.read_bytes())
    replacement.replace(wheel_path)
    with EvidenceRun(root=tmp_path, output_dir=tmp_path / "results/runs/join") as run:
        with pytest.raises(ValueError, match="artifact changed"):
            lanes.join_release_lanes(run, tmp_path, python, proof)


def test_join_rejects_mismatched_source_toolchain(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _committed_repository(tmp_path)
    python = _receipt(tmp_path, "python", monkeypatch)
    proof = _receipt(
        tmp_path, "proofs", monkeypatch, python_version="0.0.0-test-mismatch"
    )
    with EvidenceRun(root=tmp_path, output_dir=tmp_path / "results/runs/join") as run:
        with pytest.raises(ValueError, match="exact source and policy"):
            lanes.join_release_lanes(run, tmp_path, python, proof)


def test_join_cli_records_malformed_receipts_as_failed_acceptance(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _committed_repository(tmp_path)
    checkout = tmp_path.parent / f"{tmp_path.name}-join-checkout"
    output = tmp_path.parent / f"{tmp_path.name}-join-output"
    git(tmp_path, "worktree", "add", "--detach", str(checkout), "HEAD")
    (tmp_path / "results" / "runs").mkdir(parents=True)

    @contextmanager
    def acceptance_checkout(_repository: Path) -> Generator[Path, None, None]:
        yield checkout

    monkeypatch.setattr(release, "repository_root", lambda: tmp_path)
    monkeypatch.setattr(release, "acceptance_checkout", acceptance_checkout)
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "release",
            "--suite",
            "join",
            "--acceptance",
            "--python-receipt",
            str(tmp_path / "results" / "runs" / "missing-python"),
            "--proof-receipt",
            str(tmp_path / "results" / "runs" / "missing-proofs"),
            "--output-dir",
            str(output),
        ],
    )
    try:
        assert release.main() == 1
    finally:
        git(tmp_path, "worktree", "remove", "--force", str(checkout))

    manifest = json.loads((output / "manifest.json").read_text())
    steps = manifest.get("steps")
    assert is_object_list(steps)
    rejected = [
        step
        for step in steps
        if isinstance(step, dict) and step.get("name") == "release-lane-join"
    ]
    assert len(rejected) == 1
    assert rejected[0].get("outcome") == "rejected"
    assert manifest.get("outcome") == "failed"


def test_escaped_guard_interrupt_records_unconfirmed_cleanup_and_preserves_checkout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.git_source import (
        PreserveAcceptanceCheckoutError,
        acceptance_checkout,
    )

    repository = tmp_path / "repo"
    repository.mkdir()
    _committed_repository(repository)
    worktree_parent = tmp_path / "acceptance"
    checkout: Path | None = None
    evidence: EvidenceRun | None = None

    def interrupted_guard(*_args: object, **_kwargs: object) -> None:
        raise KeyboardInterrupt("interrupted during cleanup")

    monkeypatch.setattr(release, "run_guarded", interrupted_guard)
    with pytest.raises(PreserveAcceptanceCheckoutError, match="cleanup could not"):
        with acceptance_checkout(repository, worktree_parent) as active:
            checkout = active
            with EvidenceRun(
                root=active,
                output_dir=tmp_path / "interrupted-acceptance-evidence",
                evidence_mode="acceptance",
            ) as run:
                evidence = run
                release.execute(
                    run,
                    "cleanup-interrupted",
                    ("probe",),
                    acceptance=True,
                )

    try:
        assert checkout is not None and checkout.is_dir()
        assert evidence is not None
        records = evidence.manifest["steps"]
        assert is_object_list(records)
        refusal = [
            row
            for row in records
            if isinstance(row, dict) and row.get("name") == "cleanup-interrupted"
        ]
        assert len(refusal) == 1
        assert refusal[0].get("cleanup_confirmed") is False
        assert refusal[0].get("git_source_after") is None
        assert evidence.manifest.get("outcome") == "failed"
    finally:
        if checkout is not None and checkout.exists():
            git(repository, "worktree", "remove", str(checkout))
        if worktree_parent.exists():
            worktree_parent.rmdir()


def test_receipt_paths_cannot_escape_or_follow_symlinks(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _committed_repository(tmp_path)
    receipt = _receipt(tmp_path, "python", monkeypatch)
    outside = tmp_path.parent / f"{tmp_path.name}-outside"
    with pytest.raises(ValueError, match="inside this repository"):
        lanes._trusted_run_directory(outside, tmp_path)
    alias = tmp_path / "results" / "runs" / "receipt-alias"
    alias.symlink_to(receipt, target_is_directory=True)
    with pytest.raises(ValueError, match="symlink"):
        lanes._trusted_run_directory(alias, tmp_path)


def test_lane_receipt_becomes_stale_when_current_source_changes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _committed_repository(tmp_path)
    receipt = _receipt(tmp_path, "python", monkeypatch)
    (tmp_path / "src" / "number_compiler" / "__init__.py").write_text(
        "changed = True\n"
    )
    with pytest.raises(ValueError, match="stale"):
        lanes._load_receipt(receipt, tmp_path, "python")


def test_lane_output_must_be_a_fresh_run_store_child(tmp_path: Path) -> None:
    _committed_repository(tmp_path)
    runs = tmp_path / "results" / "runs"
    runs.mkdir(parents=True)
    candidate = runs / "new-run"
    lanes.validate_lane_output_path(candidate, tmp_path)
    with pytest.raises(ValueError, match="results/runs"):
        lanes.validate_lane_output_path(tmp_path / "evidence", tmp_path)
    candidate.mkdir()
    with pytest.raises(ValueError, match="fresh"):
        lanes.validate_lane_output_path(candidate, tmp_path)
