"""Reclaim only reproducible bytecode from inactive run outputs."""

from __future__ import annotations

import json
import os
import py_compile
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path

import pytest

from devtools.checks import run_retention as retention
from devtools.checks.run_retention import bytecode_candidates, remove_candidates
from devtools.maintenance import process_usage


def _bytecode(directory: Path, name: str = "module") -> Path:
    directory.mkdir(parents=True, exist_ok=True)
    (directory / f"{name}.py").write_text("value = 1\n")
    cache = directory / "__pycache__"
    cache.mkdir(exist_ok=True)
    result = cache / f"{name}.{sys.implementation.cache_tag}.pyc"
    py_compile.compile(str(directory / f"{name}.py"), cfile=str(result), doraise=True)
    return result


_GUARD_CHILD = str(
    Path(__file__).resolve().parents[1] / "support/subprocess_probes/guard_child.py"
)


def test_candidates_keep_unverifiable_content_and_running_evidence(
    tmp_path: Path,
) -> None:
    retained = _bytecode(tmp_path / "complete")
    orphan = tmp_path / "complete" / "__pycache__" / "orphan.cpython-314.pyc"
    orphan.write_bytes(b"unique")
    source_link = tmp_path / "complete" / "link.py"
    source_link.symlink_to(tmp_path / "complete" / "module.py")
    linked_cache = orphan.with_name("link.cpython-314.pyc")
    linked_cache.write_bytes(b"link")
    running = _bytecode(tmp_path / "running")
    (tmp_path / "running" / "manifest.json").write_text(
        json.dumps({"outcome": "running"})
    )
    paths = {candidate.path for candidate in bytecode_candidates(tmp_path)}
    assert paths == {str(retained.relative_to(tmp_path))}
    assert running.exists() and orphan.exists() and linked_cache.exists()


def test_foreign_or_stale_bytecode_is_retained(tmp_path: Path) -> None:
    bytecode = _bytecode(tmp_path)
    (tmp_path / "module.py").write_text("source no longer matches\n")
    assert bytecode_candidates(tmp_path) == ()
    assert bytecode.exists()


def test_apply_rechecks_snapshot_and_preserves_sources(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def inactive() -> Iterator[process_usage.ProcessEvidence]:
        return iter(())

    monkeypatch.setattr(process_usage, "owned_process_evidence", inactive)
    target = _bytecode(tmp_path)
    plan = bytecode_candidates(tmp_path)
    target.write_bytes(b"changed since dry run")
    with pytest.raises(ValueError, match="inventory changed"):
        remove_candidates(tmp_path, plan)
    assert target.exists()
    target = _bytecode(tmp_path)
    plan = bytecode_candidates(tmp_path)
    expected_size = target.stat().st_size
    assert remove_candidates(tmp_path, plan) == expected_size
    assert not target.exists()
    assert (tmp_path / "module.py").read_text() == "value = 1\n"


def test_inactive_process_check_rejects_aliased_argument(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    run = tmp_path / "run with spaces"
    alias = tmp_path / "alias with spaces"
    target = _bytecode(run)
    alias.symlink_to(run, target_is_directory=True)

    def active() -> Iterator[process_usage.ProcessEvidence]:
        yield process_usage.ProcessEvidence(tmp_path, (f"--output={alias.name}",), ())

    monkeypatch.setattr(process_usage, "owned_process_evidence", active)
    with pytest.raises(ValueError, match="still references"):
        remove_candidates(run, bytecode_candidates(run))
    assert target.exists()


def test_apply_preserves_bytecode_if_inspection_is_unavailable(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    target = _bytecode(tmp_path)

    def denied() -> Iterator[process_usage.ProcessEvidence]:
        raise process_usage.InspectionUnavailable(
            "process inspection is unavailable: permission denied"
        )

    monkeypatch.setattr(process_usage, "owned_process_evidence", denied)
    with pytest.raises(
        ValueError, match="inspection is unavailable: permission denied"
    ):
        remove_candidates(tmp_path, bytecode_candidates(tmp_path))
    assert target.is_file()


def test_apply_refuses_symlinked_run_and_substituted_cache(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    run = tmp_path / "run"
    bytecode = _bytecode(run)
    alias = tmp_path / "run-alias"
    alias.symlink_to(run, target_is_directory=True)
    plan = bytecode_candidates(run)
    with pytest.raises(ValueError, match="real directory"):
        remove_candidates(alias, plan)

    moved = tmp_path / "moved-cache"

    def replace_cache(_run: Path) -> None:
        bytecode.parent.rename(moved)
        bytecode.parent.symlink_to(moved, target_is_directory=True)

    monkeypatch.setattr(retention, "_require_inactive", replace_cache)
    with pytest.raises(ValueError, match="parent became a symlink"):
        remove_candidates(run, plan)
    assert (moved / bytecode.name).is_file()


@pytest.mark.parametrize("evidence", ["cwd", "fd", "argv"])
def test_real_process_blocks_cleanup_until_exit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, evidence: str
) -> None:
    run = tmp_path / "run with spaces"
    bytecode = _bytecode(run)
    plan = bytecode_candidates(run)
    alias = tmp_path / "alias with spaces"
    alias.symlink_to(run, target_is_directory=True)
    command = [
        sys.executable,
        _GUARD_CHILD,
        "ready",
    ]
    if evidence == "argv":
        command.append(f"--output={alias.name}")
    with (bytecode if evidence == "fd" else Path("/dev/null")).open("rb") as stdin:
        with subprocess.Popen(
            command,
            stdin=stdin,
            stdout=subprocess.PIPE,
            cwd=run if evidence == "cwd" else tmp_path,
        ) as child:
            stdin.close()  # Leave the test file open only in the child.

            def fixture_process_ids() -> set[int]:
                ids = {os.getpid()}
                if child.poll() is None:
                    ids.add(child.pid)
                return ids

            # Exercise real descriptor, argument and cwd reads for this process
            # pair. Separate refusal tests cover unrelated inaccessible PIDs.
            monkeypatch.setattr(process_usage, "_owned_pids", fixture_process_ids)
            try:
                assert (
                    child.stdout is not None and child.stdout.readline() == b"ready\n"
                )
                with pytest.raises(ValueError, match="still references"):
                    remove_candidates(run, plan)
                assert bytecode.is_file()
            finally:
                child.terminate()
                child.wait(timeout=5)
    assert remove_candidates(run, plan) == plan[0].bytes
    assert not bytecode.exists() and (run / "module.py").is_file()


def test_reconcile_only_interrupted_local_runs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import hashlib

    from devtools.checks import run_retention
    from devtools.runs import EvidenceRun
    from tests.repository.test_release_runs import source

    source(tmp_path)
    with EvidenceRun(root=tmp_path) as live:
        path = live.path / "manifest.json"
        original = path.read_bytes()
        row = json.loads(original)
        assert row["run_owner"]["run"] == live.path.name
        assert run_retention.interrupted_run(path, tmp_path) is None
    path.write_bytes(original)
    assert run_retention.interrupted_run(path, tmp_path) is None
    row["run_owner"]["pid"] = 2147483647
    path.write_text(json.dumps(row))
    assert run_retention.interrupted_run(path, tmp_path)
    row["run_owner"]["run"] = "foreign"
    path.write_text(json.dumps(row))
    assert run_retention.interrupted_run(path, tmp_path) is None
    del row["run_owner"]
    row["started_at"] = "2026-10-04T09:09:09.215405+00:00"
    prior = tmp_path / "results/runs" / ("20261004T090909Z-" + "1" * 32)
    prior.mkdir()
    path = prior / "manifest.json"
    path.write_text(json.dumps(row))
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    reboot = False

    def before_boot(_path: Path, _stamp: str) -> bool:
        return reboot

    monkeypatch.setattr(run_retention, "_prior_boot", before_boot)
    assert run_retention.interrupted_run(path, tmp_path) is None
    reboot = True
    report = run_retention.interrupted_run(path, tmp_path)
    assert report and report["outcome"] == "interrupted"
    assert report["acceptance_verified"] is False
    assert (
        report["manifest_sha256"]
        == digest
        == hashlib.sha256(path.read_bytes()).hexdigest()
    )
    row["git_source_before"]["git_commit"] = "0" * 40
    path.write_text(json.dumps(row))
    assert run_retention.interrupted_run(path, tmp_path) is None
