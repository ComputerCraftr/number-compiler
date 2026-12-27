"""Retirement must preserve evidence and fail before deletion on stale review."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tarfile
from dataclasses import asdict
from pathlib import Path

import pytest

from devtools.maintenance import artifact_retention as retention
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping


@pytest.fixture
def repository(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    root = tmp_path / "repo"
    root.mkdir()
    subprocess.run(["git", "init", "-q", str(root)], check=True)
    (root / ".gitignore").write_text("/results/\n")
    subprocess.run(["git", "add", ".gitignore"], cwd=root, check=True)
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Retention Test",
            "-c",
            "user.email=test@example.invalid",
            "commit",
            "-qm",
            "fixture",
        ],
        cwd=root,
        check=True,
    )
    (root / "results").mkdir()

    def inactive(_results: Path) -> tuple[str, ...]:
        return ()

    monkeypatch.setattr(retention, "active_paths", inactive)
    return root


def _run(root: Path, name: str = "old") -> Path:
    directory = root / "results" / "runs" / name
    directory.mkdir(parents=True)
    (directory / "manifest.json").write_text(
        json.dumps(
            {
                "outcome": "completed",
                "command": [
                    "python",
                    "-m",
                    "devtools.checks.release",
                    "--suite",
                    "unit",
                ],
                "git_source_before": {"git_commit": "old-source"},
            }
        )
    )
    (directory / "unit.log").write_text(
        "Unique historical diagnostic, retained in the archive.\n"
    )
    return directory


def _plan(root: Path) -> object:
    return json.loads(json.dumps(asdict(retention.inventory(root))))


def test_dry_run_is_explicit_and_leaves_every_artifact(
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    run = _run(repository)
    plan = repository.parent / "review.json"
    monkeypatch.setattr(retention, "repository_root", lambda: repository)
    monkeypatch.setattr(sys, "argv", ["artifact_retention", "--plan", str(plan)])
    assert retention.main() == 0
    assert plan.is_file() and (run / "unit.log").is_file()
    assert not tuple(repository.parent.glob("*.tar.gz"))
    monkeypatch.setattr(sys, "argv", ["artifact_retention"])
    with pytest.raises(SystemExit):
        retention.main()


def test_immutable_keeps_cover_provenance_receipts_references_and_active_runs(
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    for name in (
        "old",
        "current",
        "proof",
        "active",
        "referenced",
        "aggregate",
        "open",
    ):
        _run(repository, name)
    commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repository, text=True
    ).strip()
    base = repository / "results" / "runs"
    (base / "current" / "manifest.json").write_text(
        json.dumps(
            {
                "outcome": "completed",
                "git_source_after": {"git_commit": commit},
            }
        )
    )
    (base / "proof" / "isabelle.json").write_text("{}")
    (base / "active" / "manifest.json").write_text('{"outcome":"running"}')
    (base / "aggregate" / "manifest.json").write_text(
        json.dumps(
            {
                "outcome": "completed",
                "command": ["--suite", "all"],
            }
        )
    )
    (repository / "reproduce.py").write_text(
        'EVIDENCE = "results/runs/referenced/unit.log"\n'
    )
    subprocess.run(["git", "add", "reproduce.py"], cwd=repository, check=True)

    def open_run(_results: Path) -> tuple[str, ...]:
        return ("runs/open/unit.log",)

    monkeypatch.setattr(retention, "active_paths", open_run)
    units = {unit.path: unit for unit in retention.inventory(repository).units}
    assert not units["runs/old"].keep
    assert all(
        units["runs/" + name].keep
        for name in (
            "current",
            "proof",
            "active",
            "referenced",
            "aggregate",
            "open",
        )
    )
    plan = string_keyed_mapping(_plan(repository))
    assert plan is not None
    tampered = dict(plan)
    tampered["units"] = []
    with pytest.raises(ValueError, match="keep rules changed"):
        retention.apply_plan(repository, tampered, repository.parent / "bad.tar.gz")
    assert (base / "current" / "manifest.json").exists()


def test_archive_retains_unique_payload_modes_empty_directories_and_links(
    repository: Path,
) -> None:
    run = _run(repository)
    (run / "empty").mkdir()
    outside = repository.parent / "original.py"
    outside.write_text("irreplaceable source\n")
    (run / "external-link").symlink_to(outside)
    script = run / "research.py"
    script.write_bytes(b"unique prototype\n")
    script.chmod(0o750)
    os.link(script, run / "hard-link.py")
    snapshot = retention.inventory(repository)
    archive = repository.parent / "historical.tar.gz"
    summary = retention.apply_plan(repository, _plan(repository), archive)
    assert summary["retired_units"] == 1 and not run.exists()
    assert outside.read_text() == "irreplaceable source\n"
    retention.verify_archive(archive, snapshot.units[0].files)
    with tarfile.open(archive) as stream:
        member = stream.getmember("runs/old/research.py")
        assert member.mode == 0o750
        payload = stream.extractfile(member)
        assert payload is not None and payload.read() == b"unique prototype\n"
        assert stream.getmember("runs/old/external-link").issym()
        assert stream.getmember("runs/old/hard-link.py").isfile()


def test_same_size_change_invalidates_review_even_with_restored_timestamp(
    repository: Path,
) -> None:
    run = _run(repository)
    plan = _plan(repository)
    log = run / "unit.log"
    before = log.stat()
    log.write_bytes(b"X" * before.st_size)
    os.utime(log, ns=(before.st_atime_ns, before.st_mtime_ns))
    with pytest.raises(ValueError, match="inventory or keep rules changed"):
        retention.apply_plan(repository, plan, repository.parent / "stale.tar.gz")
    assert log.exists()


def test_failed_archive_verification_removes_nothing(
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    run = _run(repository)
    plan = _plan(repository)

    def reject(_archive: Path, _records: tuple[retention.FileRecord, ...]) -> None:
        raise ValueError("archive is incomplete")

    monkeypatch.setattr(retention, "verify_archive", reject)
    with pytest.raises(ValueError, match="archive is incomplete"):
        retention.apply_plan(repository, plan, repository.parent / "incomplete.tar.gz")
    assert (run / "unit.log").exists() and (run / "manifest.json").exists()


def test_process_starting_during_archive_prevents_retirement(
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    run = _run(repository)
    plan = _plan(repository)
    calls = 0

    def processes(_results: Path) -> tuple[str, ...]:
        nonlocal calls
        calls += 1
        return () if calls == 1 else ("runs/old/unit.log",)

    monkeypatch.setattr(retention, "active_paths", processes)
    archive = repository.parent / "became-active.tar.gz"
    with pytest.raises(ValueError, match="became active"):
        retention.apply_plan(repository, plan, archive)
    assert archive.is_file() and (run / "unit.log").is_file()


def test_inventory_refuses_tracked_payloads_and_symlink_roots(repository: Path) -> None:
    run = _run(repository)
    subprocess.run(
        ["git", "add", "-f", str(run / "unit.log")], cwd=repository, check=True
    )
    with pytest.raises(ValueError, match="wholly ignored"):
        retention.inventory(repository)
    subprocess.run(["git", "reset", "-q", "--", "results"], cwd=repository, check=True)
    (repository / "results").rename(repository / "actual")
    (repository / "results").symlink_to(repository / "actual", target_is_directory=True)
    with pytest.raises(ValueError, match="real directory"):
        retention.inventory(repository)


def test_plan_and_archive_cannot_be_written_inside_checkout(repository: Path) -> None:
    run = _run(repository)
    with pytest.raises(ValueError, match="outside the repository"):
        retention.apply_plan(
            repository, _plan(repository), repository / "results" / "archive.tar.gz"
        )
    assert (run / "unit.log").exists()


def test_latest_failed_receipt_does_not_supersede_latest_success(
    repository: Path,
) -> None:
    for number, name in enumerate(("superseded", "passing", "failing"), start=1):
        run = _run(repository, name)
        receipt = run / "isabelle.json"
        receipt.write_text("{}")
        os.utime(receipt, ns=(number * 10**9, number * 10**9))
        if name == "failing":
            (run / "manifest.json").write_text('{"outcome":"failed"}')
    units = {unit.path: unit for unit in retention.inventory(repository).units}
    assert not units["runs/superseded"].keep
    assert units["runs/passing"].keep and units["runs/failing"].keep


def test_comma_kernel_and_release_receipts_are_kept_separately(
    repository: Path,
) -> None:
    for stage, selector in (
        ("kernel", ["--comma-stage", "kernel"]),
        ("release", ["--comma-stage=release"]),
    ):
        run = _run(repository, stage)
        (run / "manifest.json").write_text(
            json.dumps(
                {
                    "outcome": "completed",
                    "command": [
                        "python",
                        "-m",
                        "devtools.checks.release",
                        *selector,
                    ],
                }
            )
        )
    assert all(unit.keep for unit in retention.inventory(repository).units)


def test_malformed_manifest_outcome_protects_the_run(repository: Path) -> None:
    run = _run(repository)
    (run / "manifest.json").write_text('{"outcome":[]}')
    assert retention.inventory(repository).units[0].keep == (
        "active or unreadable manifest",
    )


def test_results_root_symlink_inserted_after_recheck_blocks_removal(
    repository: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    run = _run(repository)
    plan = _plan(repository)
    real_inventory = retention.inventory
    calls = 0
    moved = repository.parent / "moved-results"

    def inventory_then_replace_root(root: Path) -> retention.Inventory:
        nonlocal calls
        result = real_inventory(root)
        calls += 1
        if calls == 2:
            results = root / "results"
            results.rename(moved)
            results.symlink_to(moved, target_is_directory=True)
        return result

    monkeypatch.setattr(retention, "inventory", inventory_then_replace_root)
    with pytest.raises(ValueError, match="artifact parent became a symlink"):
        retention.apply_plan(repository, plan, repository.parent / "archive.tar.gz")
    assert (moved / "runs" / run.name / "unit.log").is_file()


def test_process_using_runs_parent_protects_descendants(
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _run(repository)

    def open_parent(_results: Path) -> tuple[str, ...]:
        return ("runs",)

    monkeypatch.setattr(retention, "active_paths", open_parent)
    assert retention.inventory(repository).units[0].keep == (
        "referenced by a live process",
    )


def test_archive_never_overwrites_an_existing_recovery_checksum(
    repository: Path,
) -> None:
    run = _run(repository)
    archive = repository.parent / "recovery.tar.gz"
    checksum = archive.with_suffix(".gz.sha256")
    checksum.write_text("prior recovery evidence\n")
    with pytest.raises(ValueError, match="checksum destination already exists"):
        retention.apply_plan(repository, _plan(repository), archive)
    assert checksum.read_text() == "prior recovery evidence\n"
    assert not archive.exists() and (run / "unit.log").exists()


def _source_copy(repository: Path) -> tuple[str, Path]:
    commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repository, text=True
    ).strip()
    source = repository / "results" / "runs" / "copy" / "source"
    source.mkdir(parents=True)
    tree = subprocess.check_output(
        ["git", "rev-parse", "HEAD^{tree}"], cwd=repository, text=True
    ).strip()
    fmt = subprocess.check_output(
        ["git", "rev-parse", "--show-object-format"], cwd=repository, text=True
    ).strip()
    evidence = {
        "git_commit": commit,
        "git_dirty": False,
        "git_tree": tree,
        "git_object_format": fmt,
    }
    (source.parent / "manifest.json").write_text(
        json.dumps(
            {
                "outcome": "completed",
                "git_source_before": evidence,
                "git_source_after": evidence,
            }
        )
    )
    (source / ".gitignore").write_bytes((repository / ".gitignore").read_bytes())
    return commit, source


def test_git_source_copy_requires_exact_tree_and_inactive_unreferenced_path(
    repository: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    commit, source = _source_copy(repository)
    assert retention.verify_source_copy(repository, source, commit) == 1
    nested = source.parent / "nested.json"
    nested.write_text(json.dumps({"receipt": "missing.json"}))
    with pytest.raises(ValueError, match="missing path"):
        retention.verify_source_copy(repository, source, commit)
    nested.write_text(json.dumps({"source_path": "source/.gitignore"}))
    with pytest.raises(ValueError, match="references the source"):
        retention.verify_source_copy(repository, source, commit)
    nested.unlink()
    blob = subprocess.check_output(
        ["git", "rev-parse", "HEAD:.gitignore"], cwd=repository, text=True
    ).strip()
    loose = repository / ".git" / "objects" / blob[:2] / blob[2:]
    held = repository.parent / "held-blob"
    loose.rename(held)
    try:
        with pytest.raises(ValueError, match="missing Git object"):
            retention.verify_source_copy(repository, source, commit)
    finally:
        held.rename(loose)
    (source / "receipt.json").write_text("{}")
    with pytest.raises(ValueError, match="untracked"):
        retention.verify_source_copy(repository, source, commit)
    (source / "receipt.json").unlink()
    (source / ".gitignore").write_text("modified")
    with pytest.raises(ValueError, match="differs"):
        retention.verify_source_copy(repository, source, commit)
    (source / ".gitignore").unlink()
    with pytest.raises(ValueError, match="incomplete"):
        retention.verify_source_copy(repository, source, commit)
    (source / ".gitignore").write_bytes((repository / ".gitignore").read_bytes())
    with pytest.raises(ValueError, match="full Git"):
        retention.verify_source_copy(repository, source, "HEAD")
    manifest = source.parent / "manifest.json"
    saved_manifest = manifest.read_text()
    manifest.unlink()
    with pytest.raises(ValueError, match="provenance"):
        retention.verify_source_copy(repository, source, commit)
    manifest.write_text(saved_manifest)
    reference = repository / "reference.py"
    reference.write_text('PATH = "results/runs/copy/source"\n')
    subprocess.run(["git", "add", "reference.py"], cwd=repository, check=True)
    with pytest.raises(ValueError, match="referenced"):
        retention.verify_source_copy(repository, source, commit)
    subprocess.run(
        ["git", "reset", "-q", "--", "reference.py"], cwd=repository, check=True
    )

    def in_use(_root: Path) -> tuple[str, ...]:
        return ("runs/copy",)

    monkeypatch.setattr(retention, "active_paths", in_use)
    with pytest.raises(ValueError, match="live process"):
        retention.verify_source_copy(repository, source, commit)


def test_compact_source_copy_pins_commit_and_preserves_unique_sibling(
    repository: Path,
) -> None:
    commit, source = _source_copy(repository)
    unit = source.parent
    receipt = unit / "receipt.json"
    receipt.write_text('{"status":"unique evidence"}')
    manifest = repository.parent / "copy-manifest.json"
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Retention Test",
            "-c",
            "user.email=test@example.invalid",
            "commit",
            "--allow-empty",
            "-qm",
            "other",
        ],
        cwd=repository,
        check=True,
    )
    other = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repository, text=True
    ).strip()
    pin = "refs/retention/source/" + commit
    subprocess.run(["git", "update-ref", pin, other], cwd=repository, check=True)
    with pytest.raises(ValueError, match="different object"):
        retention.compact_source_copy(repository, source, commit, manifest)
    assert source.exists() and receipt.exists()
    manifest.unlink()
    subprocess.run(["git", "update-ref", "-d", pin], cwd=repository, check=True)
    result = retention.compact_source_copy(repository, source, commit, manifest)
    assert result["files"] == 1 and not source.exists()
    assert json.loads(receipt.read_text())["status"] == "unique evidence"
    data = json.loads(manifest.read_text())
    assert data["commit"] == commit and data["source"] == "runs/copy/source"
    assert (
        subprocess.check_output(
            ["git", "rev-parse", data["pin"]], cwd=repository, text=True
        ).strip()
        == commit
    )


@pytest.mark.parametrize("name", ["old.whl", "pyvenv.cfg", "module.pyc", "build.ninja"])
def test_generated_output_is_neither_a_receipt_nor_an_archive_candidate(
    repository: Path, name: str
) -> None:
    run = _run(repository)
    payload = run / name
    payload.write_bytes(b"generated")
    (unit,) = retention.inventory(repository).units
    assert unit.keep == ("build output requires separate consumer and recovery review",)
    archive = repository.parent / "unique.tar.gz"
    retention.apply_plan(repository, _plan(repository), archive)
    with tarfile.open(archive) as stream:
        assert not stream.getnames()
    assert payload.read_bytes() == b"generated"
