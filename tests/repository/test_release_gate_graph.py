"""Guard aggregate gate ordering and abort on unsafe acceptance state."""

from __future__ import annotations

from argparse import Namespace
from collections.abc import Generator, Mapping
from contextlib import contextmanager
from pathlib import Path

import pytest

from devtools.checks import release
from devtools.checks.guard_output import GuardResult
from devtools.checks.validation_policy import PYTHON_COMMAND
from devtools.git_source import (
    PreserveAcceptanceCheckoutError,
    acceptance_checkout,
)
from devtools.runs import EvidenceRun
from tests.support.git_repositories import commit_fixture, git


def _committed_source(root: Path) -> None:
    (root / ".gitignore").write_text("/results/\n")
    (root / "src").mkdir()
    (root / "src" / "sample.py").write_text("value = 1\n")
    commit_fixture(root)


def _patch_native_exports(monkeypatch: pytest.MonkeyPatch, called: list[str]) -> None:
    from devtools.checks import (
        antihydra_arithmetic_export,
        antihydra_physical_export,
        fermat_source_exports,
    )

    class Export:
        session = "Required"

        def check(self, *_args: object, **_kwargs: object) -> bool:
            called.append("export")
            return True

    monkeypatch.setattr(fermat_source_exports, "fermat_four_native_export", Export)
    monkeypatch.setattr(fermat_source_exports, "fermat_tripling_native_export", Export)
    monkeypatch.setattr(
        antihydra_arithmetic_export, "antihydra_arithmetic_native_export", Export
    )
    monkeypatch.setattr(
        antihydra_physical_export, "antihydra_physical_native_export", Export
    )


@pytest.mark.parametrize(
    ("quality_passed", "python_passed"),
    ((False, False), (True, False), (False, True), (True, True)),
)
def test_full_gate_runs_both_lanes_after_ordinary_failures(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    quality_passed: bool,
    python_passed: bool,
) -> None:
    _committed_source(tmp_path)
    called: list[str] = []

    def quality_gate(
        *_args: object, acceptance: bool = False, **_kwargs: object
    ) -> bool:
        assert acceptance
        called.append("quality")
        return quality_passed

    def python_gate(
        *_args: object, acceptance: bool = False, **_kwargs: object
    ) -> bool:
        assert acceptance
        called.append("python")
        return python_passed

    @contextmanager
    def native_gate(
        *_args: object, enabled: bool, **_kwargs: object
    ) -> Generator[bool, None, None]:
        assert enabled
        called.append("native")
        yield True

    def attempt_proofs(
        run: EvidenceRun,
        _executable: str,
        _sessions: tuple[str, ...],
        *,
        acceptance: bool = False,
    ) -> bool:
        assert acceptance
        called.append("proofs")
        run.record({"name": "proofs", "outcome": "completed"})
        return True

    _patch_native_exports(monkeypatch, called)
    monkeypatch.setattr(release, "quality", quality_gate)
    monkeypatch.setattr(release, "pytest_suite", python_gate)
    monkeypatch.setattr(release, "acceptance_native", native_gate)
    monkeypatch.setattr(release, "proofs", attempt_proofs)

    def comma_export(*_args: object) -> bool:
        called.append("comma-export")
        return True

    monkeypatch.setattr(release, "comma_release_export", comma_export)

    options = Namespace(
        output_dir=tmp_path.parent / f"{tmp_path.name}-evidence",
        comma_stage=None,
        suite="all",
        workers=None,
        isabelle="isabelle",
        select=(),
        profile=False,
        unit_only=False,
        timings=(),
        session=(),
    )
    status, run = release._run(tmp_path, tmp_path, options, True)

    expected_passed = quality_passed and python_passed
    assert status == (0 if expected_passed else 1)
    assert called == [
        "quality",
        "native",
        "python",
        "proofs",
        *("export",) * 4,
        "comma-export",
    ]
    assert run.manifest["outcome"] == ("completed" if expected_passed else "failed")


@pytest.mark.parametrize("unsafe_state", ("cleanup", "source"))
def test_acceptance_gate_aborts_after_cleanup_or_source_integrity_failure(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    unsafe_state: str,
) -> None:
    _committed_source(tmp_path)
    if unsafe_state == "cleanup":
        result = GuardResult(
            schema=2,
            outcome="timeout",
            child_returncode=-15,
            elapsed_seconds=1.0,
            sampled_peak_bytes=128,
            memory_limit_bytes=4 * 1024**3,
            memory_measurement="test",
            sample_interval_seconds=0.05,
            samples=1,
            output_bytes=0,
            detail="descendant remained live",
            cleanup_confirmed=False,
        )

        def guarded(*_args: object, **_kwargs: object) -> GuardResult:
            return result

    else:
        result = GuardResult(
            schema=2,
            outcome="completed",
            child_returncode=0,
            elapsed_seconds=1.0,
            sampled_peak_bytes=128,
            memory_limit_bytes=4 * 1024**3,
            memory_measurement="test",
            sample_interval_seconds=0.05,
            samples=1,
            output_bytes=0,
            detail="",
        )

        def guarded(*_args: object, **_kwargs: object) -> GuardResult:
            (tmp_path / "src" / "sample.py").write_text("value = 2\n")
            return result

    monkeypatch.setattr(release, "run_guarded", guarded)
    with EvidenceRun(root=tmp_path, evidence_mode="acceptance") as run:
        with pytest.raises(
            PreserveAcceptanceCheckoutError, match="aborting remaining gates"
        ):
            release.execute(
                run,
                "integrity-probe",
                ("probe",),
                PYTHON_COMMAND,
                acceptance=True,
            )

    steps = run.manifest["steps"]
    assert isinstance(steps, list)
    assert any(
        isinstance(step, Mapping)
        and step.get("name") == "integrity-probe"
        and (
            step.get("cleanup_confirmed") is False
            if unsafe_state == "cleanup"
            else step.get("git_state_stable_for_mode") is False
        )
        for step in steps
    )


def test_confirmed_timeout_is_a_failed_stage_that_can_retire_checkout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = tmp_path / "repo"
    root.mkdir()
    _committed_source(root)
    worktree_parent = tmp_path / "acceptance"
    checkout: Path | None = None

    with acceptance_checkout(root, worktree_parent) as active:
        checkout = active
        result = GuardResult(
            schema=2,
            outcome="timeout",
            child_returncode=-15,
            elapsed_seconds=1.0,
            sampled_peak_bytes=128,
            memory_limit_bytes=4 * 1024**3,
            memory_measurement="test",
            sample_interval_seconds=0.05,
            samples=1,
            output_bytes=0,
            detail="stage timed out; descendants exited",
            cleanup_confirmed=True,
        )
        monkeypatch.setattr(release, "run_guarded", lambda *_args, **_kwargs: result)
        with EvidenceRun(root=active, evidence_mode="acceptance") as run:
            assert not release.execute(
                run,
                "ordinary-timeout",
                ("probe",),
                PYTHON_COMMAND,
                acceptance=True,
            )

    assert checkout is not None
    assert not checkout.exists()


@pytest.mark.parametrize("owned_parent", (False, True))
def test_unconfirmed_cleanup_preserves_acceptance_checkout(
    tmp_path: Path,
    owned_parent: bool,
) -> None:
    root = tmp_path / "repo"
    root.mkdir()
    _committed_source(root)
    worktree_parent = None if owned_parent else tmp_path / "acceptance"
    checkout: Path | None = None

    with pytest.raises(PreserveAcceptanceCheckoutError) as failure:
        with acceptance_checkout(root, worktree_parent) as active:
            checkout = active
            raise PreserveAcceptanceCheckoutError(
                f"descendant cleanup was unconfirmed; preserving checkout at {active}"
            )

    assert checkout is not None
    try:
        assert checkout.is_dir()
        assert checkout.parent.is_dir()
        assert str(checkout) in str(failure.value)
    finally:
        git(root, "worktree", "remove", str(checkout))
        if owned_parent:
            checkout.parent.rmdir()
