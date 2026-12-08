"""Guard no-build Isabelle cache diagnostics and their authority boundary."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

from devtools.checks import isabelle_preflight, release
from devtools.checks.isabelle_preflight import freshness_status, proof_build_command
from devtools.checks.validation_policy import (
    ISABELLE_JOBS,
    ISABELLE_OPTIONS,
)
from tests.support.git_repositories import commit_fixture


def _process(outcome: str, code: int) -> dict[str, object]:
    return {
        "process_outcome": outcome,
        "child_returncode": code,
        "cleanup_confirmed": True,
        "git_state_stable_for_mode": True,
    }


def test_preflight_build_uses_exact_proof_flags_and_selection() -> None:
    selection = ("-d", "/checked/source/proofs/isabelle", "Root")
    normal = proof_build_command("isabelle", selection)
    preflight = proof_build_command("isabelle", selection, no_build=True)
    assert preflight[:4] == normal[:4]
    assert tuple(flag for flag in preflight if flag != "-n") == normal
    assert preflight[-len(selection) :] == selection
    assert preflight[preflight.index("-j") + 1] == str(ISABELLE_JOBS)
    for option in ISABELLE_OPTIONS:
        assert option in preflight


@pytest.mark.parametrize("name", ["Root", "Parent"])
def test_preflight_reports_missing_or_stale_heap_without_guessing(name: str) -> None:
    result = freshness_status(
        f"Session Pure/Pure\nSession Unsorted/Parent\nSession Unsorted/Root\nSkipping {name} ...\nUnfinished session(s): {name}\n",
        ("Pure", "Parent", "Root"),
        _process("child_failed", 1),
    )
    assert result == ("needs_build", (name,))


def test_preflight_accepts_complete_warm_inventory_only() -> None:
    assert freshness_status(
        "Session Pure/Pure\nSession Unsorted/Root\n",
        ("Pure", "Root"),
        _process("completed", 0),
    ) == ("up_to_date", ())


@pytest.mark.parametrize(
    ("log", "change"),
    (
        ("Skipping Foreign ...\nUnfinished session(s): Foreign\n", {}),
        ("Skipping Root ...\n", {}),
        ("Skipping Root ...\nUnfinished session(s): Root\n", {"child_returncode": 2}),
        ("*** malformed source\n", {}),
        ("Building Root ...\n", {}),
        (
            "Skipping Root ...\nUnfinished session(s): Root\n",
            {"cleanup_confirmed": False},
        ),
        (
            "Skipping Root ...\nUnfinished session(s): Root\n",
            {"git_state_stable_for_mode": False},
        ),
        (
            "Skipping Root ...\nUnfinished session(s): Root\n",
            {"process_outcome": "timeout"},
        ),
    ),
)
def test_preflight_rejects_incomplete_or_unsafe_results(
    log: str, change: dict[str, object]
) -> None:
    process = {**_process("child_failed", 1), **change}
    with pytest.raises(ValueError):
        freshness_status(
            "Session Pure/Pure\nSession Unsorted/Root\n" + log,
            ("Pure", "Root"),
            process,
        )


def test_preflight_rejects_malformed_native_output_even_on_zero_exit() -> None:
    with pytest.raises(ValueError):
        freshness_status(
            "Session Unsorted/Root\nSkipping malformed!\n",
            ("Root",),
            _process("completed", 0),
        )


def test_preflight_rejects_missing_native_session_output() -> None:
    with pytest.raises(ValueError):
        freshness_status("", ("Root",), _process("completed", 0))


def test_preflight_rejects_empty_native_inventory() -> None:
    with pytest.raises(ValueError):
        freshness_status("", (), _process("completed", 0))


@pytest.mark.parametrize("current", [True, False])
def test_preflight_cli_uses_stable_cache_without_certifying_proofs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, current: bool
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / ".gitignore").write_text("/results/\n")
    (repository / "src").mkdir()
    (repository / "src" / "sample.py").write_text("value = 1\n")
    commit_fixture(repository)

    cache_path = tmp_path / "cache"
    output = tmp_path / "evidence"
    calls: list[str] = []

    def diagnostic(
        run: object, executable: str, sessions: tuple[str, ...], execute: object
    ) -> bool:
        del executable, execute
        from devtools.checks.isabelle_cache import active_isabelle_cache
        from devtools.runs import EvidenceRun

        assert isinstance(run, EvidenceRun)
        cache = active_isabelle_cache()
        assert cache is not None and cache.root == cache_path.resolve()
        assert run.root == (cache_path / "worktree").resolve()
        assert sessions == ("Root",)
        calls.append("preflight")
        run.record(
            {
                "name": "proof-cache-freshness",
                "outcome": "up_to_date" if current else "needs_build",
                "authority": "diagnostic_only",
            }
        )
        return current

    def unexpected(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("preflight invoked a proof, Python suite, or release join")

    monkeypatch.setattr(release, "repository_root", lambda: repository)
    monkeypatch.setattr(isabelle_preflight, "proof_cache_preflight", diagnostic)
    monkeypatch.setattr(release, "proofs", unexpected)
    monkeypatch.setattr(release, "pytest_suite", unexpected)
    monkeypatch.setattr(release, "issue_lane_origin", unexpected)
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "release",
            "--suite",
            "proof-preflight",
            "--acceptance",
            "--isabelle-cache",
            str(cache_path),
            "--session",
            "Root",
            "--output-dir",
            str(output),
        ],
    )

    assert release.main() == (0 if current else 1)
    assert calls == ["preflight"]
    manifest = json.loads((output / "manifest.json").read_text())
    assert manifest["acceptance_verified"] is False
    assert manifest["cacheable"] is False
    assert manifest["reusable"] is False
    assert not (cache_path / "active.json").exists()
    assert not (cache_path / "worktree").exists()


@pytest.mark.parametrize(
    "arguments",
    (
        ("--isabelle-cache", "cache"),
        ("--acceptance",),
        ("--acceptance", "--isabelle-cache", "cache", "--select", "tests"),
    ),
)
def test_preflight_cli_rejects_unsafe_options(
    monkeypatch: pytest.MonkeyPatch, arguments: tuple[str, ...]
) -> None:
    monkeypatch.setattr(
        sys, "argv", ["release", "--suite", "proof-preflight", *arguments]
    )
    with pytest.raises(SystemExit) as stopped:
        release.main()
    assert stopped.value.code == 2
