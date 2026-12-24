"""Evidence ownership survives fresh runs, interruption and proof relocation."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from collections.abc import Mapping
from itertools import pairwise
from pathlib import Path
from typing import cast

import pytest

from devtools.checks.isabelle_session_watchdog import IsabelleSessionWatchdog
from devtools.checks.pytest_commands import RELEASE_MARK
from devtools.checks.release_workers import MAX_WORKERS
from devtools.checks.validation_policy import (
    ISABELLE_MEMORY_BYTES,
    ISABELLE_SESSION_SECONDS,
    PYTHON_COMMAND,
    PYTHON_SUITE,
    ExecutionPolicy,
    isabelle_policy,
)
from devtools.git_source import (
    AcceptanceCheckoutError,
    acceptance_checkout,
    git_source,
)
from devtools.runs import EvidenceRun
from tests.support.git_repositories import commit_fixture, git

LEGACY_PROOF_PROFILE_ENV = "COMMA_PROFILE_LOG"


def test_python_tool_versions_do_not_probe_foreign_path_installations(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from devtools import runs

    def locate(name: str) -> None:
        assert name != "ruff", "the interpreter owns the pinned Ruff version"

    def no_subprocess(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("Python tool inventory must not probe Isabelle")

    monkeypatch.setattr(shutil, "which", locate)
    monkeypatch.setattr(subprocess, "run", no_subprocess)
    monkeypatch.delenv("NUMBER_COMPILER_NODE", raising=False)

    def version(_name: str) -> str:
        return "pinned-version"

    monkeypatch.setattr(runs, "version", version)
    tools = runs.tool_versions()
    assert tools["ruff"] == "pinned-version"
    assert "isabelle" not in tools


def source(tmp_path: Path) -> Path:
    (tmp_path / ".gitignore").write_text("/results/\n")
    (tmp_path / "pyproject.toml").write_text('[project]\nversion="0.0.0"\n')
    proof = tmp_path / "proofs/isabelle/Test.thy"
    proof.parent.mkdir(parents=True)
    proof.write_text("theory Test imports Main begin end\n")
    isabelle_root = tmp_path / "proofs/isabelle"
    (isabelle_root / "ROOT").write_text(
        "session Base = HOL +\n"
        "  theories\n"
        "    Test\n"
        'session Prefix_Effect_Core in "prefix" = Base +\n'
    )
    (isabelle_root / "prefix").mkdir()
    commit_fixture(tmp_path)
    return proof


def manifest_steps_named(run: EvidenceRun, name: str) -> list[dict[str, object]]:
    steps = run.manifest.get("steps")
    assert isinstance(steps, list)
    return [
        cast(dict[str, object], step)
        for step in cast(list[object], steps)
        if isinstance(step, dict)
        and cast(dict[object, object], step).get("name") == name
    ]


def test_git_provenance_tracks_proof_changes_without_file_scans(
    tmp_path: Path,
) -> None:
    proof = source(tmp_path)
    before = git_source(tmp_path)
    proof.write_text(proof.read_text() + "\n(* altered proof *)\n")
    dirty = git_source(tmp_path)
    assert dirty.commit == before.commit
    assert dirty.tree == before.tree
    assert dirty.dirty
    git(tmp_path, "add", "proofs")
    git(
        tmp_path,
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.invalid",
        "commit",
        "-qm",
        "proof update",
        check=True,
    )
    after = git_source(tmp_path)
    assert not after.dirty
    assert after.commit != before.commit
    assert after.tree != before.tree


def test_fresh_runs_and_manifest_completeness(tmp_path: Path) -> None:
    source(tmp_path)
    with EvidenceRun(
        root=tmp_path, command=("probe",), limits={"seconds": 35}
    ) as first:
        first.record({"command": ["probe"], "outcome": "completed"})
    with EvidenceRun(root=tmp_path) as second:
        assert first.path != second.path
    payload = json.loads((first.path / "manifest.json").read_text())
    assert payload["outcome"] == "completed"
    assert payload["git_source_before"] == payload["git_source_after"]
    assert payload["git_identity_unchanged"] is True
    assert payload["cacheable"] is False
    assert payload["limits"] == {"seconds": 35}
    assert payload["schema_version"] == 2
    assert payload["execution_metrics_schema"] == 9
    assert payload["tool_versions"]["python"]
    assert payload["started_at"] and payload["finished_at"]
    with pytest.raises(FileExistsError):
        EvidenceRun(root=tmp_path, output_dir=first.path)
    with pytest.raises(ValueError, match="completed"):
        first.record({"outcome": "changed"})


def test_interrupted_and_changed_runs_never_pass(tmp_path: Path) -> None:
    proof = source(tmp_path)
    run = EvidenceRun(root=tmp_path)
    with pytest.raises(KeyboardInterrupt), run:
        raise KeyboardInterrupt()
    assert run.manifest["outcome"] == "interrupted"
    with EvidenceRun(root=tmp_path) as changed:
        proof.write_text("changed\n")
    assert changed.manifest["outcome"] == "completed"
    assert changed.manifest["git_identity_unchanged"] is True
    after = changed.manifest["git_source_after"]
    assert type(after) is dict and after["git_dirty"] is True
    assert changed.manifest["cacheable"] is False


def test_evidence_context_reentry_preserves_owner_and_bytecode_state(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    source(tmp_path)
    monkeypatch.setattr(sys, "dont_write_bytecode", False)
    with EvidenceRun(root=tmp_path) as run:
        assert sys.dont_write_bytecode
        with pytest.raises(ValueError, match="more than once"), run:
            pytest.fail("reentry must not close the outer evidence")
        assert not run.closed
        assert sys.dont_write_bytecode
        run.record({"outcome": "completed"})
    assert run.closed
    assert not sys.dont_write_bytecode
    with pytest.raises(ValueError, match="more than once"), run:
        pytest.fail("completed evidence must not regain context ownership")
    assert not sys.dont_write_bytecode


def test_gitignore_allows_new_sprint_and_ignores_generated_paths() -> None:
    import subprocess

    from devtools.paths import repository_root

    root = repository_root()
    for path, ignored in (
        ("results/runs/arbitrary/report.json", True),
        ("results/current/week-of-2026-10-04/new-topic.md", True),
        ("docs/sprints/week-of-2026-10-04/new-topic.md", False),
    ):
        result = subprocess.run(
            ["git", "check-ignore", "--no-index", "-q", path], cwd=root, check=False
        )
        assert result.returncode == (0 if ignored else 1)


def test_dirty_development_runs_are_diagnostic_only(tmp_path: Path) -> None:
    source(tmp_path)
    (tmp_path / "new_source.py").write_text("value = 1\n")
    with EvidenceRun(root=tmp_path) as run:
        before = run.manifest["git_source_before"]
        assert type(before) is dict and before["git_dirty"] is True
    assert run.manifest["outcome"] == "completed"
    assert run.manifest["cacheable"] is False


def test_only_successful_clean_acceptance_worktree_can_be_reusable(
    tmp_path: Path,
) -> None:
    source(tmp_path)
    with acceptance_checkout(tmp_path) as checkout:
        run = EvidenceRun(
            root=checkout,
            output_dir=tmp_path / "results" / "runs" / "acceptance-output",
            evidence_mode="acceptance",
        )
        with run:
            run.record({"outcome": "completed"})
    run.mark_acceptance_complete()
    assert run.manifest["acceptance_verified"] is True
    assert run.manifest["cacheable"] is True
    assert run.manifest["reusable"] is True


def test_development_and_failed_acceptance_cannot_be_certified(tmp_path: Path) -> None:
    source(tmp_path)
    with EvidenceRun(root=tmp_path) as development:
        pass
    with pytest.raises(ValueError, match="development"):
        development.mark_acceptance_complete()
    with acceptance_checkout(tmp_path) as checkout:
        failed = EvidenceRun(
            root=checkout,
            output_dir=tmp_path / "results" / "runs" / "failed-output",
            evidence_mode="acceptance",
        )
        with pytest.raises(RuntimeError, match="fixture failure"), failed:
            failed.record({"outcome": "failed"})
            raise RuntimeError("fixture failure")
    with pytest.raises(ValueError, match="completed"):
        failed.mark_acceptance_complete()


def test_checkout_cleanup_failure_revokes_acceptance_evidence(tmp_path: Path) -> None:
    source(tmp_path)
    worktree_parent = tmp_path.parent / f"{tmp_path.name}-acceptance"
    run: EvidenceRun | None = None
    checkout: Path | None = None
    with (
        pytest.raises(AcceptanceCheckoutError, match="was preserved"),
        acceptance_checkout(tmp_path, worktree_parent) as active_checkout,
    ):
        checkout = active_checkout
        active_run = EvidenceRun(
            root=active_checkout,
            output_dir=tmp_path / "results" / "runs" / "acceptance-cleanup",
            evidence_mode="acceptance",
        )
        run = active_run
        with active_run:
            active_run.record({"outcome": "completed"})
        proof = active_checkout / "proofs/isabelle/Test.thy"
        proof.write_text(proof.read_text() + "\n(* cleanup failure *)\n")
    assert run is not None and checkout is not None
    run.mark_acceptance_failed("acceptance checkout cleanup failed")
    assert run.manifest["outcome"] == "acceptance_verification_failed"
    assert run.manifest["acceptance_verified"] is False
    assert run.manifest["cacheable"] is False
    assert run.manifest["reusable"] is False
    after = run.manifest["git_source_after_acceptance_checkout"]
    assert isinstance(after, dict) and after["git_dirty"] is True
    try:
        git(tmp_path, "worktree", "remove", "--force", str(checkout))
    finally:
        worktree_parent.rmdir()


@pytest.mark.parametrize("process_outcome", ["memory_limit", "timeout", "child_failed"])
def test_source_change_preserves_process_failure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, process_outcome: str
) -> None:
    from devtools.checks import release
    from devtools.checks.process_guard import GuardResult

    proof = source(tmp_path)

    def failed_child(*args: object, **kwargs: object) -> GuardResult:
        proof.write_text(proof.read_text() + "\n(* concurrent edit *)\n")
        return GuardResult(
            schema=1,
            outcome=process_outcome,
            child_returncode=-15,
            elapsed_seconds=60,
            sampled_peak_bytes=4096 * 1024**2,
            memory_limit_bytes=4096 * 1024**2,
            memory_measurement="test",
            sample_interval_seconds=0.05,
            samples=1,
            output_bytes=0,
            detail="",
        )

    monkeypatch.setattr(release, "run_guarded", failed_child)
    with EvidenceRun(root=tmp_path) as run:
        assert not release.execute(
            run,
            "proof",
            ("isabelle",),
            ExecutionPolicy(60, 6 * 1024**3),
        )
        step = json.loads((run.path / "proof.json").read_text())
        assert step["git_revision_stable"] is True
        assert step["git_source_before"]["git_dirty"] is False
        assert step["git_source_after"]["git_dirty"] is True
        assert step["process_outcome"] == process_outcome
        assert step["child_returncode"] == -15


@pytest.mark.parametrize("elapsed", ["0:00:01", "0:05:01"])
def test_release_proof_selection_preserves_aggregate_and_limits(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, elapsed: str
) -> None:
    from devtools.checks import release

    source(tmp_path)
    monkeypatch.delenv("NUMBER_COMPILER_PROOF_PROGRESS", raising=False)
    monkeypatch.delenv("ISABELLE_PROOF_PROFILE_LOG", raising=False)
    calls: list[tuple[str, tuple[str, ...], int, int]] = []
    watchdogs: list[IsabelleSessionWatchdog] = []

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy,
        *,
        acceptance: bool = False,
        pytest_run: bool = False,
        record_fields: Mapping[str, object] | None = None,
        progress_watchdog: IsabelleSessionWatchdog | None = None,
        proof_generation: str | None = None,
    ) -> bool:
        del acceptance, pytest_run, record_fields
        calls.append(
            (
                name,
                command,
                int(policy.timeout_seconds),
                int(policy.memory_bytes) // (1024**2),
            )
        )
        if name == "isabelle-version":
            (run.path / "isabelle-version.log").write_text("Isabelle2026-1\n")
        elif name == "proof-session-inventory":
            (run.path / "proof-session-inventory.log").write_text(
                "Base\nPrefix_Effect_Core\n"
            )
        elif name == "proof-session-build-inventory":
            (run.path / "proof-session-build-inventory.log").write_text(
                "Base\nPrefix_Effect_Core\n"
            )
        elif name == "proofs":
            assert progress_watchdog is not None
            progress = progress_watchdog.proof_progress
            assert progress is not None
            assert proof_generation == progress.progress.run_id
            assert "NUMBER_COMPILER_PROOF_PROGRESS=coarse" in command
            watchdogs.append(progress_watchdog)
            proof_log = run.path / "proofs.log"
            proof_log.write_text(
                "Finished Base (0:00:01 elapsed time)\n"
                f"Finished Prefix_Effect_Core ({elapsed} elapsed time)\n"
            )
            for line in proof_log.read_bytes().splitlines(keepends=True):
                progress_watchdog.observe_output(line, 1.0)
        return True

    monkeypatch.setattr(release, "execute", execute)
    with EvidenceRun(root=tmp_path) as run:
        assert release.proofs(run, "isabelle", ()) is (elapsed == "0:00:01")
        assert release.proofs(run, "isabelle", ("Prefix_Effect_Core",)) is (
            elapsed == "0:00:01"
        )
    assert calls[0][1] == ("isabelle", "version")
    assert calls[1][0] == "proof-session-inventory"
    assert "-b" not in calls[1][1]
    assert calls[2][0] == "proof-session-build-inventory"
    assert "-b" in calls[2][1]
    assert "-D" in calls[1][1] and "-d" not in calls[1][1]
    assert "-D" in calls[2][1] and "-d" not in calls[2][1]
    assert calls[1][1][-1] == calls[2][1][-1]
    assert calls[4][1] == ("isabelle", "version")
    assert calls[5][0] == "proof-session-inventory"
    assert "-b" not in calls[5][1]
    assert calls[6][0] == "proof-session-build-inventory"
    assert "-b" in calls[6][1]
    assert "-d" in calls[5][1] and "-D" not in calls[5][1]
    assert "-d" in calls[6][1] and "-D" not in calls[6][1]
    assert calls[5][1][-1] == calls[6][1][-1] == "Prefix_Effect_Core"
    assert len(watchdogs) == 2
    assert all(
        watchdog.limit_seconds == ISABELLE_SESSION_SECONDS for watchdog in watchdogs
    )
    assert all(
        watchdog.admitted_sessions == {"Base", "Prefix_Effect_Core"}
        for watchdog in watchdogs
    )
    selected_policy = isabelle_policy(2)
    assert selected_policy.timeout_seconds == ISABELLE_SESSION_SECONDS * 3
    assert [(name, seconds, memory) for name, _, seconds, memory in calls] == [
        (
            "isabelle-version",
            ISABELLE_SESSION_SECONDS,
            ISABELLE_MEMORY_BYTES // (1024**2),
        ),
        (
            "proof-session-inventory",
            ISABELLE_SESSION_SECONDS,
            ISABELLE_MEMORY_BYTES // (1024**2),
        ),
        (
            "proof-session-build-inventory",
            ISABELLE_SESSION_SECONDS,
            ISABELLE_MEMORY_BYTES // (1024**2),
        ),
        (
            "proofs",
            int(selected_policy.timeout_seconds),
            selected_policy.memory_bytes // (1024**2),
        ),
        (
            "isabelle-version",
            ISABELLE_SESSION_SECONDS,
            ISABELLE_MEMORY_BYTES // (1024**2),
        ),
        (
            "proof-session-inventory",
            ISABELLE_SESSION_SECONDS,
            ISABELLE_MEMORY_BYTES // (1024**2),
        ),
        (
            "proof-session-build-inventory",
            ISABELLE_SESSION_SECONDS,
            ISABELLE_MEMORY_BYTES // (1024**2),
        ),
        (
            "proofs",
            int(selected_policy.timeout_seconds),
            selected_policy.memory_bytes // (1024**2),
        ),
    ]
    failures = manifest_steps_named(run, "proof-session-duration-gate")
    assert len(failures) == (0 if elapsed == "0:00:01" else 2)
    assert any(
        step.get("tool_versions") == {"isabelle": "Isabelle2026-1"}
        for step in manifest_steps_named(run, "isabelle-version-observation")
    )
    for _, command, _, _ in (calls[3], calls[7]):
        # Isabelle clears _JAVA_OPTIONS during its settings initialization.
        # Apply the actual heap limits inside that initialized environment.
        assert command[:2] == ("isabelle", "env")
        assert command[2] == (
            "ISABELLE_TOOL_JAVA_OPTIONS="
            "-Djava.awt.headless=true -Xms128m -Xmx1024m -Xss16m"
        )
        assert command[3] == "ML_OPTIONS=--minheap 128 --maxheap 4096"
        build = command.index("build")
        assert command[build - 1 : build + 1] == ("isabelle", "build")
        assert ("-o", f"timeout={ISABELLE_SESSION_SECONDS}") in tuple(pairwise(command))


def test_release_proofs_records_live_session_timeout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import release

    source(tmp_path)
    monkeypatch.delenv("NUMBER_COMPILER_PROOF_PROGRESS", raising=False)
    monkeypatch.delenv("ISABELLE_PROOF_PROFILE_LOG", raising=False)

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy,
        *,
        acceptance: bool = False,
        pytest_run: bool = False,
        record_fields: Mapping[str, object] | None = None,
        progress_watchdog: IsabelleSessionWatchdog | None = None,
        proof_generation: str | None = None,
    ) -> bool:
        del policy, acceptance, pytest_run, record_fields
        if name == "isabelle-version":
            (run.path / "isabelle-version.log").write_text("Isabelle2026-1\n")
        elif name == "proof-session-inventory":
            (run.path / "proof-session-inventory.log").write_text("Base\n")
        elif name == "proof-session-build-inventory":
            (run.path / "proof-session-build-inventory.log").write_text("Base\n")
        elif name == "proofs":
            assert progress_watchdog is not None
            progress = progress_watchdog.proof_progress
            assert progress is not None
            assert proof_generation == progress.progress.run_id
            assert "NUMBER_COMPILER_PROOF_PROGRESS=coarse" in command
            (run.path / "proofs.log").write_text("Building Base ...\n")
            progress_watchdog.observe_output(b"Building Base ...\n", 0.0)
            assert progress_watchdog.check(ISABELLE_SESSION_SECONDS) is not None
            return False
        return True

    monkeypatch.setattr(release, "execute", execute)
    with EvidenceRun(root=tmp_path) as run:
        assert not release.proofs(run, "isabelle", ("Base",))
    gates = manifest_steps_named(run, "proof-session-duration-gate")
    assert len(gates) == 1
    assert gates[0]["session"] == "Base"
    assert gates[0]["limit_seconds"] == ISABELLE_SESSION_SECONDS
    summaries = manifest_steps_named(run, "proof-build-session-summary")
    assert len(summaries) == 1
    assert summaries[0]["outcome"] == "partial"
    assert summaries[0]["started_sessions"] == ["Base"]
    assert summaries[0]["finished_sessions"] == []
    # An interrupted build cannot establish that an unreported heap was reused.
    assert summaries[0]["reused_sessions"] is None


def test_release_proofs_profiles_to_fresh_run_file_and_honors_explicit_path(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import release

    source(tmp_path)
    monkeypatch.delenv("NUMBER_COMPILER_PROOF_PROGRESS", raising=False)
    monkeypatch.delenv("ISABELLE_PROOF_PROFILE_LOG", raising=False)
    explicit_path = tmp_path / "caller-profile.log"
    explicit_path.write_text("existing evidence\n", encoding="utf-8")
    observed_commands: list[tuple[str, ...]] = []

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy,
        *,
        acceptance: bool = False,
        pytest_run: bool = False,
        record_fields: Mapping[str, object] | None = None,
        progress_watchdog: IsabelleSessionWatchdog | None = None,
        proof_generation: str | None = None,
    ) -> bool:
        del policy, acceptance, pytest_run
        observed_commands.append(command)
        if name == "isabelle-version":
            (run.path / "isabelle-version.log").write_text("Isabelle2026-1\n")
        elif name == "proof-session-inventory":
            (run.path / "proof-session-inventory.log").write_text("Base\n")
        elif name == "proof-session-build-inventory":
            (run.path / "proof-session-build-inventory.log").write_text("Base\n")
        elif name == "proofs":
            assert progress_watchdog is not None
            (run.path / "proofs.log").write_text(
                "Finished Base (0:00:01 elapsed time)\n"
            )
            assignments = [
                item.removeprefix("ISABELLE_PROOF_PROFILE_LOG=")
                for item in command
                if item.startswith("ISABELLE_PROOF_PROFILE_LOG=")
            ]
            mode = run.manifest["proof_progress_mode"]
            if mode == "off":
                assert proof_generation is None
                assert progress_watchdog.proof_progress is None
                assert not any(
                    item.startswith("NUMBER_COMPILER_PROOF_PROGRESS")
                    for item in command
                )
            else:
                progress = progress_watchdog.proof_progress
                assert progress is not None
                assert proof_generation == progress.progress.run_id
                assert (
                    f"NUMBER_COMPILER_PROOF_PROGRESS_RUN={proof_generation}" in command
                )
                assert f"NUMBER_COMPILER_PROOF_PROGRESS={mode}" in command
            if assignments:
                with Path(assignments[0]).open("a", encoding="utf-8") as profile:
                    profile.write("profile event\n")
            run.record({"name": "proofs", **(record_fields or {})})
        return True

    monkeypatch.setattr(release, "execute", execute)

    monkeypatch.setenv("ISABELLE_PROOF_PROFILE_LOG", "1")
    with EvidenceRun(root=tmp_path) as automatic:
        assert release.proofs(automatic, "isabelle", ("Base",))
    automatic_path = automatic.manifest["profile_path"]
    assert isinstance(automatic_path, str)
    assert Path(automatic_path).parent == automatic.path
    assert Path(automatic_path).read_text(encoding="utf-8") == "profile event\n"
    build_step = manifest_steps_named(automatic, "proofs")[0]
    assert build_step["profile_path"] == automatic_path
    assert build_step["profile_enabled"] is True
    assert f"ISABELLE_PROOF_PROFILE_LOG={automatic_path}" in observed_commands[-1]

    monkeypatch.setenv("ISABELLE_PROOF_PROFILE_LOG", str(explicit_path))
    with EvidenceRun(root=tmp_path) as explicit:
        assert release.proofs(explicit, "isabelle", ("Base",))
    assert explicit.manifest["profile_path"] == str(explicit_path)
    assert explicit_path.read_text(encoding="utf-8") == (
        "existing evidence\nprofile event\n"
    )
    assert f"ISABELLE_PROOF_PROFILE_LOG={explicit_path}" in observed_commands[-1]

    monkeypatch.delenv("ISABELLE_PROOF_PROFILE_LOG")
    # The retired spelling must not activate instrumentation on its own.
    monkeypatch.setenv(LEGACY_PROOF_PROFILE_ENV, "1")
    with EvidenceRun(root=tmp_path) as disabled:
        assert release.proofs(disabled, "isabelle", ("Base",))
    assert disabled.manifest["profile_path"] is None
    profile_step = manifest_steps_named(disabled, "proof-profile-configuration")[0]
    assert profile_step == {
        "name": "proof-profile-configuration",
        "outcome": "disabled",
        "profile_path": None,
    }
    assert not any(
        item.startswith("ISABELLE_PROOF_PROFILE_LOG=") for item in observed_commands[-1]
    )

    monkeypatch.setenv("NUMBER_COMPILER_PROOF_PROGRESS", "off")
    with EvidenceRun(root=tmp_path) as off:
        assert release.proofs(off, "isabelle", ("Base",))
    assert off.manifest["proof_progress_mode"] == "off"
    assert off.manifest["proof_progress_path"] is None

    monkeypatch.setenv("NUMBER_COMPILER_PROOF_PROGRESS", "detailed")
    with EvidenceRun(root=tmp_path) as detailed:
        assert release.proofs(detailed, "isabelle", ("Base",))
    assert detailed.manifest["proof_progress_mode"] == "detailed"
    assert isinstance(detailed.manifest["profile_path"], str)


def test_isabelle_profile_readers_use_shared_name_and_family_labels() -> None:
    root = Path(__file__).resolve().parents[2] / "proofs/isabelle/families"
    for family in ("comma", "five_reverse"):
        for path in (root / family).rglob("*"):
            if path.suffix in (".ML", ".thy"):
                contents = path.read_text(encoding="utf-8")
                assert LEGACY_PROOF_PROFILE_ENV not in contents, path

    readers = {
        "comma/shared/arithmetic/comma_entry_arithmetic/proof_profile.ML": "family=comma",
        "comma/shared/path_laws/comma_decade_orbit/Comma_Decade_Orbit_Arithmetic.thy": "family=comma",
        "five_reverse/five_reverse/Five_Reverse_Prefix_Bridge.thy": "family=5rev10",
    }
    for name, family in readers.items():
        source_text = (root / name).read_text(encoding="utf-8")
        assert 'getenv "ISABELLE_PROOF_PROFILE_LOG"' in source_text
        assert family in source_text


@pytest.mark.parametrize("acceptance", [False, True])
def test_release_quality_failure_stops_later_checks(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, acceptance: bool
) -> None:
    from devtools.checks import release

    source(tmp_path)
    calls: list[str] = []

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy = PYTHON_COMMAND,
        *,
        acceptance: bool = False,
        pytest_run: bool = False,
    ) -> bool:
        del run, pytest_run
        calls.append(name)
        assert policy.timeout_seconds == 60
        assert policy.memory_bytes == 4 * 1024**3
        if name in ("ruff", "format"):
            assert command[:3] == (sys.executable, "-m", "ruff")
        if name == "proof-index":
            assert ("--require-comma-release-owner" in command) is acceptance
            assert "--release-summary-json" in command
        return name != "mypy"

    def npm_install(_root: Path) -> tuple[str, ...]:
        return ("npm", "ci", "--ignore-scripts")

    monkeypatch.setattr(release, "execute", execute)
    monkeypatch.setattr(release, "npm_install_command", npm_install)

    def violations(_root: Path) -> list[str]:
        return []

    monkeypatch.setattr(release, "python_toolchain_violations", violations)
    with EvidenceRun(root=tmp_path) as run:
        assert not release.quality(run, acceptance=acceptance)
    assert calls == [
        "proof-index",
        "ruff",
        "format",
        "dependency-consistency",
        "docs",
        "policy",
        *(["pyright-locked-install"] if acceptance else []),
        "mypy",
    ]


def test_native_quality_lane_runs_only_its_staged_checker(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import native_quality_stages, release

    source(tmp_path)
    called: list[bool] = []

    def native(run: EvidenceRun, execute: object, *, acceptance: bool) -> bool:
        called.append(acceptance)
        return True

    monkeypatch.setattr(native_quality_stages, "native_quality_stages", native)
    output = tmp_path / "results" / "native-quality"
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(release, "repository_root", lambda: tmp_path)
    monkeypatch.setattr(
        sys,
        "argv",
        ["release", "--suite", "native-quality", "--output-dir", str(output)],
    )
    assert release.main() == 0
    manifest = cast(
        dict[str, object], json.loads((output / "manifest.json").read_text())
    )
    assert manifest["outcome"] == "completed"
    assert called == [False]


def test_serial_baseline_enforces_validator_time_gate(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import release

    source(tmp_path)
    with EvidenceRun(root=tmp_path) as run:
        (run.path / "all-collect.log").write_text(
            "tests/test_example.py::test_example\n"
        )

        def execute(*args: object, **kwargs: object) -> bool:
            return True

        def validate(*args: object, **kwargs: object) -> dict[str, bool]:
            return {"serial_time_gate_passed": False}

        monkeypatch.setattr(release, "execute", execute)
        monkeypatch.setattr(release, "validate_serial_release", validate)
        assert not release.pytest_suite(run, "serial-baseline")
    assert "300-second" in str(run.manifest["steps"])


def test_full_release_uses_one_worker_plan(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import release

    source(tmp_path)
    calls: list[tuple[object, ...]] = []

    def run_pytest_workers(*args: object, **kwargs: object) -> bool:
        assert tuple(kwargs) == ("execute", "timings")
        calls.append(args)
        return True

    def unexpected(*args: object, **kwargs: object) -> bool:
        raise AssertionError(
            "the full release must not require a second serial invocation"
        )

    monkeypatch.setattr(release, "run_pytest_workers", run_pytest_workers)
    monkeypatch.setattr(release, "execute", unexpected)
    with EvidenceRun(root=tmp_path) as run:
        assert release.pytest_suite(run, "all", acceptance=True)
    assert calls == [
        (run, "all", ("tests",), RELEASE_MARK, MAX_WORKERS, PYTHON_SUITE, True)
    ]


def test_release_proof_roots_preserve_comma_artifact_dependencies() -> None:
    from devtools.checks.isabelle_registry import discover_sessions, release_proof_roots
    from devtools.checks.isabelle_syntax import session_dependency_closure

    root = Path(__file__).resolve().parents[2] / "proofs/isabelle"
    sessions = discover_sessions(root)
    release = release_proof_roots(sessions)
    closure = set(session_dependency_closure(sessions, release))
    for artifact in (
        "Comma_Source_Cycle_Release",
        "Comma_Source_Entry_Release",
        "Comma_Packed_Entry_Band",
    ):
        assert artifact in release
        assert set(session_dependency_closure(sessions, (artifact,))) <= closure
    outside_release = {
        session.name
        for session in sessions
        if session.directory.parts[:2] != ("families", "comma")
        and session.name not in closure
    }
    heights = "Extension Inputs Bracket Scale Sources Mask Stream Assembly".split()
    heights += [f"Bits{i}{s}" for i in range(4) for s in ("_459", "_684", "_855", "")]
    quadratic = "Bridge General_Sound Hull Mask Prefix Sound Source".split()
    assert outside_release == {"Double_Reverse_Height_" + n for n in heights} | {
        "Double_Reverse_Quadratic_" + n for n in quadratic
    }
    for optional in (
        "Comma_CRT_Checked_Stop_Provider",
        "Comma_Bounded_Decade_Regression",
        "Comma_Bounded_Decade_Regression_Level2",
    ):
        assert optional not in closure
        assert optional in session_dependency_closure(sessions, (optional,))
    source_summary = set(
        session_dependency_closure(sessions, ("Comma_CRT_Checked_Stop_Provider",))
    )
    assert {
        "Comma_CRT_Compact_Summary",
        "Comma_CRT_All_Representatives",
    } <= source_summary
    assert "Comma_Decade_Summary_Checked" not in source_summary


def test_proof_selection_keeps_required_diagnostics_and_allows_explicit_audits(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import isabelle_registry, release
    from devtools.checks.isabelle_syntax import Session

    source(tmp_path)
    sessions = (
        Session("Required", Path("shared"), "HOL", ("Needed_Audit",), ()),
        Session("Needed_Audit", Path("families/comma/audit/needed"), "HOL", (), ()),
        Session("Optional_Audit", Path("families/comma/audit/optional"), "HOL", (), ()),
    )

    def selected_sessions(_root: Path) -> tuple[Session, ...]:
        return sessions

    monkeypatch.setattr(isabelle_registry, "discover_sessions", selected_sessions)
    calls: list[tuple[str, ...]] = []
    import_inventory = ["HOL", "Needed_Audit", "Required"]
    build_inventory = ["HOL", "Required"]

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        _policy: ExecutionPolicy,
        **_kwargs: object,
    ) -> bool:
        calls.append(command)
        (run.path / (name + ".log")).write_text(
            {
                "isabelle-version": "Isabelle2026\n",
                "proof-session-inventory": "\n".join(import_inventory) + "\n",
                "proof-session-build-inventory": "\n".join(build_inventory) + "\n",
                "proofs": "",
            }[name]
        )
        return True

    monkeypatch.setattr(release, "execute", execute)
    with EvidenceRun(root=tmp_path) as run:
        assert release.proofs(run, "isabelle", ())
        assert calls[1][-1:] == calls[2][-1:] == calls[3][-1:] == ("Required",)
        assert "-d" in calls[1] and "-D" not in calls[1]
        assert "-d" in calls[2] and "-D" not in calls[2]
        assert "-b" not in calls[1] and "-b" in calls[2]

        # A native inventory may include installation ancestors, not unrelated
        # project roots, and it must include every required project dependency.
        import_inventory.remove("Needed_Audit")
        assert not release.proofs(run, "isabelle", ())
        import_inventory.extend(("Needed_Audit", "Optional_Audit"))
        assert not release.proofs(run, "isabelle", ())

        import_inventory[:] = ["HOL", "Needed_Audit", "Required"]
        build_inventory.remove("Required")
        assert not release.proofs(run, "isabelle", ())

        build_inventory.extend(("Required", "Optional_Audit"))
        assert not release.proofs(run, "isabelle", ())

        import_inventory[:] = ["HOL", "Optional_Audit"]
        build_inventory[:] = ["HOL", "Optional_Audit"]
        assert release.proofs(run, "isabelle", ("Optional_Audit",))
        assert calls[-3][-1:] == calls[-2][-1:] == calls[-1][-1:] == ("Optional_Audit",)


def test_scoped_comma_proofs_accept_import_and_build_inventories_separately(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import release
    from devtools.checks.isabelle_registry import discover_sessions
    from devtools.checks.isabelle_syntax import (
        session_dependency_closure,
        session_parent_closure,
    )

    source(tmp_path)
    monkeypatch.delenv("NUMBER_COMPILER_PROOF_PROGRESS", raising=False)
    monkeypatch.delenv("ISABELLE_PROOF_PROFILE_LOG", raising=False)
    proof_root = Path(__file__).resolve().parents[2] / "proofs/isabelle"

    def theory_root(_root: Path) -> Path:
        return proof_root

    monkeypatch.setattr(release, "isabelle_root", theory_root)

    roots = (
        "Comma_Symbolic_Source_Live_Cycle_Candidate",
        "Comma_CRT_Ordered_Real_Future",
    )
    declared = discover_sessions(proof_root)
    import_closure = session_dependency_closure(declared, roots)
    build_closure = session_parent_closure(declared, roots)
    imports = set(import_closure)
    builds = set(build_closure)
    assert set(roots) <= builds < imports
    assert "Comma_CRT_Ordered_Future_Ports" in imports - builds

    # The local Isabelle 2026 `sessions` command includes imported sessions;
    # `sessions -b` lists the parent-heap build chain only.
    external_sessions = (
        "Pure",
        "HOL",
        "HOL-Computational_Algebra",
        "HOL-Number_Theory",
    )
    import_inventory = (*external_sessions, *import_closure)
    build_inventory = (*external_sessions, *build_closure)
    calls: list[tuple[str, tuple[str, ...], Mapping[str, object] | None]] = []

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        _policy: ExecutionPolicy,
        *,
        record_fields: Mapping[str, object] | None = None,
        progress_watchdog: IsabelleSessionWatchdog | None = None,
        **_kwargs: object,
    ) -> bool:
        calls.append((name, command, record_fields))
        if name == "isabelle-version":
            (run.path / "isabelle-version.log").write_text("Isabelle2026-1\n")
        elif name == "proof-session-inventory":
            (run.path / "proof-session-inventory.log").write_text(
                "\n".join(import_inventory) + "\n"
            )
        elif name == "proof-session-build-inventory":
            (run.path / "proof-session-build-inventory.log").write_text(
                "\n".join(build_inventory) + "\n"
            )
        elif name == "proofs":
            assert progress_watchdog is not None
            assert progress_watchdog.admitted_sessions == frozenset(build_inventory)
            assert record_fields is not None
            assert record_fields["selected_root_sessions"] == list(roots)
            assert record_fields["session_import_inventory_count"] == len(
                import_inventory
            )
            assert record_fields["session_build_inventory_count"] == len(
                build_inventory
            )
            assert record_fields["project_import_dependency_session_count"] == len(
                import_closure
            )
            assert record_fields["project_build_dependency_session_count"] == len(
                build_closure
            )
            (run.path / "proofs.log").write_text("")
            run.record({"name": "proofs", **record_fields})
        return True

    monkeypatch.setattr(release, "execute", execute)
    with EvidenceRun(root=tmp_path) as run:
        assert release.proofs(run, "isabelle", roots)

    inventory_steps = [call for call in calls if call[0] == "proof-session-inventory"]
    build_steps = [call for call in calls if call[0] == "proof-session-build-inventory"]
    proof_steps = [call for call in calls if call[0] == "proofs"]
    assert len(inventory_steps) == len(build_steps) == len(proof_steps) == 1
    assert "-b" not in inventory_steps[0][1]
    assert "-b" in build_steps[0][1]
    assert proof_steps[0][1][-2:] == roots
