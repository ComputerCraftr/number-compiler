"""Worker-lock admission failure must not create child or unsafe cleanup claims."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from devtools.runs import EvidenceRun
from tests.support.git_repositories import commit_fixture


def test_worker_lock_busy_records_unstarted_child_and_clean_retirement(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import release
    from devtools.checks.process_guard import GuardLockBusy

    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / ".gitignore").write_text("/results/\n")
    (repository / "source.txt").write_text("source\n")
    commit_fixture(repository)

    def busy(*_args: object, **_kwargs: object) -> None:
        raise GuardLockBusy(35, "worker lock busy")

    monkeypatch.setattr(release, "run_guarded", busy)
    with EvidenceRun(root=repository) as run:
        assert not release.execute(run, "proof", ("isabelle",), acceptance=True)
        step = json.loads((run.path / "proof.json").read_text())
        assert step["outcome"] == "guard_busy"
        assert step["child_started"] is False
        assert step["cleanup_confirmed"] is True
        assert step["git_state_stable_for_mode"] is True
        assert not (run.path / "proof.log").exists()


def test_unrelated_blocking_error_is_not_marked_as_safe_cleanup(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import release

    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / ".gitignore").write_text("/results/\n")
    (repository / "source.txt").write_text("source\n")
    commit_fixture(repository)

    def unrelated(*_args: object, **_kwargs: object) -> None:
        raise BlockingIOError(35, "unrelated failure")

    monkeypatch.setattr(release, "run_guarded", unrelated)
    with EvidenceRun(root=repository) as run:
        with pytest.raises(BlockingIOError):
            release.execute(run, "proof", ("isabelle",), acceptance=True)
        assert not (run.path / "proof.json").exists()


def test_busy_cache_run_retires_checkout_and_admission_marker(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import fcntl
    import sys
    from functools import partial

    from devtools.checks import release
    from devtools.checks.process_guard import run_guarded

    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / ".gitignore").write_text("/results/\n")
    (repository / "source.txt").write_text("source\n")
    commit_fixture(repository)
    cache = tmp_path / "cache"
    output = tmp_path / "evidence"

    def check_proofs(
        run: EvidenceRun,
        executable: str,
        sessions: tuple[str, ...],
        *,
        acceptance: bool,
    ) -> bool:
        assert sessions == ("Root",)
        return release.execute(run, "proof", (executable,), acceptance=acceptance)

    monkeypatch.setattr(release, "repository_root", lambda: repository)
    monkeypatch.setattr(
        release, "run_guarded", partial(run_guarded, lock_path=tmp_path / "busy.lock")
    )
    monkeypatch.setattr(release, "proofs", check_proofs)
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "release",
            "--suite",
            "proofs",
            "--acceptance",
            "--session",
            "Root",
            "--isabelle-cache",
            str(cache),
            "--output-dir",
            str(output),
        ],
    )
    with (tmp_path / "busy.lock").open("a+b") as held:
        fcntl.flock(held, fcntl.LOCK_EX | fcntl.LOCK_NB)
        assert release.main() == 1
    step = json.loads((output / "proof.json").read_text())
    assert step["outcome"] == "guard_busy"
    assert step["child_started"] is False
    assert step["cleanup_confirmed"] is True
    assert not (cache / "active.json").exists()
    assert not (cache / "worktree").exists()
