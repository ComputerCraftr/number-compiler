"""Guard aggregate gate ordering and abort on unsafe acceptance state."""

from __future__ import annotations

import json
import platform
import sys
from collections.abc import Generator
from contextlib import contextmanager
from pathlib import Path

import pytest

from devtools.checks import release
from devtools.checks.durable_receipts import durable_receipt_root
from devtools.checks.guard_output import GuardResult
from devtools.checks.release_workers import MAX_WORKERS
from devtools.checks.validation_policy import PYTHON_COMMAND
from devtools.git_source import (
    PreserveAcceptanceCheckoutError,
    acceptance_checkout,
)
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    object_mapping,
)
from tests.support.durable_receipts_fixture import (
    injected_durable_store as injected_durable_store,
)
from tests.support.git_repositories import commit_fixture, git


def _committed_source(root: Path) -> None:
    (root / ".gitignore").write_text("/results/\n")
    (root / "src").mkdir()
    (root / "src" / "sample.py").write_text("value = 1\n")
    commit_fixture(root)
    git(root, "branch", "-M", "main")
    git(root, "remote", "add", "origin", str(root))


def _patch_native_exports(monkeypatch: pytest.MonkeyPatch, called: list[str]) -> None:
    from devtools.checks.native_proof_exports import NativeProofExport

    def record_export(
        self: NativeProofExport, *_args: object, **_kwargs: object
    ) -> bool:
        called.append(self.name)
        return True

    monkeypatch.setattr(NativeProofExport, "check", record_export)


@pytest.mark.parametrize(
    ("suite", "quality_passed", "python_passed", "proof_passed"),
    (
        ("all", False, False, True),
        ("all", True, False, True),
        ("all", False, True, True),
        ("all", True, True, True),
        ("python", True, True, True),
        ("python", True, False, True),
        ("proof-release", False, False, True),
        ("proof-release", False, False, False),
        ("all", True, True, False),
    ),
)
def test_release_gate_runs_the_selected_lanes(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    suite: str,
    quality_passed: bool,
    python_passed: bool,
    proof_passed: bool,
) -> None:
    _committed_source(tmp_path)
    called: list[str] = []

    def quality_gate(
        _run: EvidenceRun, *, acceptance: bool, workers: int, **kwargs: object
    ) -> bool:
        assert callable(kwargs["source_unit"])
        assert acceptance
        assert workers == (3 if suite == "python" else MAX_WORKERS)
        called.append("quality")
        return quality_passed

    def python_gate(
        _run: EvidenceRun,
        selection: str,
        selectors: tuple[str, ...],
        *,
        acceptance: bool,
        workers: int | None,
        **_kwargs: object,
    ) -> bool:
        assert acceptance
        assert selection == "all" and not selectors
        assert workers == (3 if suite == "python" else None)
        called.append("python")
        return python_passed

    @contextmanager
    def native_gate(
        *_args: object, enabled: bool, installed_pair: bool
    ) -> Generator[bool, None, None]:
        assert enabled and installed_pair == (suite == "python")
        called.append("native")
        yield True

    def attempt_proofs(
        run: EvidenceRun,
        _executable: str,
        sessions: tuple[str, ...],
        *,
        acceptance: bool = False,
    ) -> bool:
        assert acceptance and not sessions
        called.append("proofs")
        run.record(
            {"name": "proofs", "outcome": "completed" if proof_passed else "failed"}
        )
        return proof_passed

    _patch_native_exports(monkeypatch, called)
    monkeypatch.setattr(release, "quality", quality_gate)
    monkeypatch.setattr(release, "pytest_suite", python_gate)
    monkeypatch.setattr(release, "acceptance_native", native_gate)
    monkeypatch.setattr(release, "proofs", attempt_proofs)

    def comma_export(*_args: object) -> bool:
        called.append("comma-export")
        return True

    monkeypatch.setattr(release, "comma_release_export", comma_export)

    def seal_lane(repository: Path, directory: Path, lane: str) -> None:
        assert repository == tmp_path.resolve() and directory == output.resolve()
        assert (
            git(repository, "worktree", "list", "--porcelain").count("worktree ") == 1
        )
        manifest = json.loads((directory / "manifest.json").read_text())
        assert manifest["acceptance_verified"] is True
        assert any(
            step.get("name") == "release-lane-contract"
            and step.get("lane") == lane
            and step.get("scope") == "full"
            for step in manifest["steps"]
        )
        called.append(f"seal-{lane}")

    monkeypatch.setattr(release, "issue_lane_origin", seal_lane)
    runs = durable_receipt_root(tmp_path) / "runs"
    runs.mkdir(parents=True, mode=0o700)
    output = runs / "acceptance"
    command = ["release", "--suite", suite, "--acceptance", "--output-dir", str(output)]
    if suite == "python":
        command.extend(("--workers", "3"))
    monkeypatch.setattr(sys, "argv", command)
    monkeypatch.setattr(release, "repository_root", lambda: tmp_path)

    expected: list[str] = []
    passed = True
    if suite in ("all", "python"):
        expected.append("quality")
        if quality_passed:
            expected.extend(("native", "python"))
        passed = quality_passed and python_passed
    if passed and suite in ("all", "proof-release"):
        expected.append("proofs")
        if proof_passed:
            expected.extend(
                (
                    "fermat-four",
                    "fermat-tripling",
                    "antihydra-arithmetic",
                    "antihydra-physical",
                    "seed196-cut151",
                    "seed196-cut152",
                    "seed1-cut109",
                    "comma-export",
                )
            )
        passed = proof_passed and passed
    if passed and suite in ("python", "proof-release"):
        expected.append("seal-python" if suite == "python" else "seal-proofs")
    assert release.main() == int(not passed)
    assert called == expected
    record = json.loads((output / "manifest.json").read_text())["steps"][0]
    assert record["name"] == "main-commit-policy"
    assert record["base"] == record["candidate"] == git(tmp_path, "rev-parse", "HEAD")


@pytest.mark.parametrize(
    ("suite", "options", "message"),
    (
        ("python", (), "require --acceptance"),
        ("python", ("--acceptance", "--select", "tests"), "--select applies only"),
        (
            "proof-release",
            ("--acceptance", "--session", "Demo"),
            "--session is only valid",
        ),
        (
            "python",
            ("--acceptance", "--isabelle-cache", "cache"),
            "only applies to Isabelle",
        ),
    ),
)
def test_standalone_release_rejects_incomplete_or_inapplicable_options(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    suite: str,
    options: tuple[str, ...],
    message: str,
) -> None:
    monkeypatch.setattr(sys, "argv", ["release", "--suite", suite, *options])
    with pytest.raises(SystemExit) as stopped:
        release.main()
    assert stopped.value.code == 2
    assert message in capsys.readouterr().err


def test_release_rejects_unexpected_python_before_work(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    output = tmp_path / "not-started"
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "release",
            "--suite",
            "unit",
            "--expect-python",
            "0.0.0",
            "--output-dir",
            str(output),
        ],
    )
    with pytest.raises(SystemExit) as stopped:
        release.main()
    assert stopped.value.code == 2
    assert (
        f"expected Python 0.0.0, got {platform.python_version()}"
        in capsys.readouterr().err
    )
    assert not output.exists()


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
    assert is_object_list(steps)
    assert any(
        (record := object_mapping(step)) is not None
        and record.get("name") == "integrity-probe"
        and (
            record.get("cleanup_confirmed") is False
            if unsafe_state == "cleanup"
            else record.get("git_state_stable_for_mode") is False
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

        def guard_timeout(*_args: object, **_kwargs: object) -> GuardResult:
            return result

        monkeypatch.setattr(release, "run_guarded", guard_timeout)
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


@pytest.mark.parametrize(
    "case", ("success", "failed", "interrupted", "checkout_failed")
)
def test_release_entry_preserves_pending_publication_and_owned_scratch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, case: str
) -> None:
    import os
    import signal
    from collections.abc import Callable
    from contextlib import ExitStack
    from typing import Any, cast

    from devtools.checks import acceptance_native, package_scratch
    from tests.support.private_attributes import private_test_attribute

    _committed_source(tmp_path)
    registry = tmp_path.parent / (tmp_path.name + "-scratch-registry")
    registry.mkdir(mode=0o700)

    def fixture_registry(_root: Path) -> Path:
        return registry

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    monkeypatch.setattr(release, "repository_root", lambda: tmp_path)

    def quality(*_args: object, **_kwargs: object) -> bool:
        return True

    monkeypatch.setattr(release, "quality", quality)
    lease_paths: list[Path] = []
    seals: list[str] = []

    @contextmanager
    def checkout(_repository: Path) -> Generator[Path, None, None]:
        yield tmp_path
        if case == "checkout_failed":
            raise ValueError("injected checkout retirement failure")

    @contextmanager
    def native(
        run: EvidenceRun, *_args: object, **_kwargs: object
    ) -> Generator[bool, None, None]:
        wheel = run.path / "designated.whl"
        wheel.write_bytes(b"preserve designated artifact")
        lease = package_scratch.claim_package_scratch(tmp_path)
        lease_paths.append(lease.path)
        close = cast(
            Callable[..., Any],
            private_test_attribute(acceptance_native, "_close_package_scratch"),
        )
        with ExitStack() as cleanup:
            cleanup.callback(close, lease)
            yield True

    def test_gate(*_args: object, **_kwargs: object) -> bool:
        if case == "interrupted":
            os.kill(os.getpid(), signal.SIGTERM)
        return case != "failed"

    original_mark = EvidenceRun.mark_acceptance_complete

    def mark(run: EvidenceRun) -> None:
        assert run.manifest["outcome"] == "completed"
        assert run.manifest["cacheable"] is False
        assert run.manifest["reusable"] is False
        assert not lease_paths[0].exists()
        assert (
            run.path / "designated.whl"
        ).read_bytes() == b"preserve designated artifact"
        original_mark(run)

    monkeypatch.setattr(release, "acceptance_checkout", checkout)
    monkeypatch.setattr(release, "acceptance_native", native)
    monkeypatch.setattr(release, "pytest_suite", test_gate)
    monkeypatch.setattr(EvidenceRun, "mark_acceptance_complete", mark)

    def issue(_repo: Path, _path: Path, lane: str) -> None:
        seals.append(lane)

    monkeypatch.setattr(release, "issue_lane_origin", issue)
    runs = durable_receipt_root(tmp_path) / "runs"
    runs.mkdir(parents=True, mode=0o700)
    output = runs / "publication-fault"
    monkeypatch.setattr(
        sys,
        "argv",
        ["release", "--suite", "python", "--acceptance", "--output-dir", str(output)],
    )
    if case == "interrupted":
        with pytest.raises(KeyboardInterrupt, match="received signal"):
            release.main()
    else:
        assert release.main() == (0 if case == "success" else 1)
    manifest = json.loads((output / "manifest.json").read_text())
    assert (output / "designated.whl").read_bytes() == b"preserve designated artifact"
    assert seals == (["python"] if case == "success" else [])
    if case == "success":
        assert manifest["cacheable"] is True and manifest["reusable"] is True
    elif case == "interrupted":
        assert manifest["outcome"] == "interrupted"
        assert manifest["cacheable"] is False and manifest["reusable"] is False
        assert lease_paths[0].is_dir()
    else:
        assert manifest["cacheable"] is False and manifest["reusable"] is False
        assert not lease_paths[0].exists()
