"""Run repository validation under one shared, guarded execution policy."""

from __future__ import annotations

import argparse
import json
import os
import platform
import signal
import sys
import tempfile
import time
from collections.abc import Callable, Mapping
from contextlib import ExitStack, nullcontext
from dataclasses import asdict
from pathlib import Path
from types import FrameType
from uuid import uuid4

from devtools.benchmarks.pytest_timing import phase_summary
from devtools.checks import policy_report_handoff as policy_handoff
from devtools.checks import proof_index_report_handoff as proof_index_handoff
from devtools.checks.acceptance_native import acceptance_native
from devtools.checks.guard_output import EMPTY_LOG_SHA256
from devtools.checks.isabelle_session_watchdog import (
    IsabelleSessionWatchdog,
)
from devtools.checks.package_release import package_command
from devtools.checks.process_guard import (
    DEADLINE_ENV,
    MEMORY_BUDGET_ENV,
    PROOF_GENERATION_ENV,
    GuardLockBusy,
    guard_context_is_live,
    run_guarded,
)
from devtools.checks.pyright_policy import node_executable
from devtools.checks.pyright_runner import (
    acceptance_pyright_environment,
    run_pyright_quality,
)
from devtools.checks.pytest_commands import pytest_command as pytest_command
from devtools.checks.pytest_plan import reject_test_evidence, run_pytest_workers
from devtools.checks.pytest_policy import ACTIVE_TEST_ENV
from devtools.checks.pytest_selection import P0 as P0
from devtools.checks.pytest_selection import pytest_selection as pytest_selection
from devtools.checks.release_lane_evidence import (
    issue_lane_origin,
    join_release_lanes,
    record_guard_interruption,
    record_lane_contract,
    validate_lane_output_path,
)
from devtools.checks.release_options import release_parser, validate_release_options
from devtools.checks.release_workers import MAX_WORKERS
from devtools.checks.test_run_evidence import (
    PROVENANCE_MODE_ENV,
    pytest_environment,
    validate_evidence,
    validate_serial_release,
)
from devtools.checks.toolchain_policy import python_toolchain_violations
from devtools.checks.validation_policy import (
    POLICY_VERSION,
    PYTEST_RUNNER_ENV,
    PYTHON_COMMAND,
    PYTHON_SUITE,
    PYTHON_TEST,
    PYTHON_TEST_SECONDS,
    ExecutionPolicy,
    evidence_limits,
)
from devtools.git_source import (
    PreserveAcceptanceCheckoutError,
    acceptance_checkout,
    git_source,
)
from devtools.paths import isabelle_root, repository_root
from devtools.runs import EvidenceRun, default_evidence_directory
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_dictionary,
    is_object_list_instance,
)

ACCEPTANCE_ROOT_ENV = "NUMBER_COMPILER_ACCEPTANCE_ROOT"


def _git_revision_stable(
    before: dict[str, str | bool], after: dict[str, str | bool]
) -> bool:
    return all(
        before[key] == after[key]
        for key in ("git_commit", "git_tree", "git_object_format")
    )


def _git_stable_for_mode(
    before: dict[str, str | bool],
    after: dict[str, str | bool],
    *,
    acceptance: bool,
) -> bool:
    revision_stable = _git_revision_stable(before, after)
    return revision_stable and (
        not acceptance or (before["git_dirty"] is False and after["git_dirty"] is False)
    )


def _acceptance_environment(root: Path, environment: dict[str, str]) -> None:
    """Make acceptance subprocesses import Python sources from the worktree."""
    source = (root / "src").resolve()
    environment["PYTHONPATH"] = str(source)
    environment[ACCEPTANCE_ROOT_ENV] = str(root.resolve())
    environment[PROVENANCE_MODE_ENV] = "acceptance"


def execute(
    run: EvidenceRun,
    name: str,
    command: tuple[str, ...],
    policy: ExecutionPolicy = PYTHON_COMMAND,
    *,
    acceptance: bool = False,
    pytest_run: bool = False,
    worker_active_paths: tuple[Path, ...] = (),
    record_fields: Mapping[str, object] | None = None,
    progress_watchdog: IsabelleSessionWatchdog | None = None,
    proof_generation: str | None = None,
    output_limit_bytes: int = 8 * 1024**2,
) -> bool:
    before = git_source(run.root).as_dict()
    generation = proof_generation if proof_generation is not None else uuid4().hex
    environment = pytest_environment()
    pytest_context = pytest_run or bool(worker_active_paths)
    policy_handoff.configure(run, name, pytest_context, before, generation, environment)
    proof_index_handoff.configure(
        run, name, pytest_context, before, generation, environment
    )
    environment[PROOF_GENERATION_ENV] = generation
    deadline = time.monotonic() + policy.timeout_seconds
    parent_deadline = os.environ.get(DEADLINE_ENV)
    if parent_deadline is not None:
        deadline = min(deadline, float(parent_deadline))
    environment[DEADLINE_ENV] = str(deadline)
    parent_memory = os.environ.get(MEMORY_BUDGET_ENV)
    memory_bytes = policy.memory_bytes
    if parent_memory is not None:
        memory_bytes = min(memory_bytes, int(parent_memory))
    environment[MEMORY_BUDGET_ENV] = str(memory_bytes)
    environment[PROVENANCE_MODE_ENV] = "acceptance" if acceptance else "development"
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    active_path = run.path / f"{name}.active-test"
    timing_path = run.path / f"{name}.phases.jsonl"
    if pytest_context:
        environment[PYTEST_RUNNER_ENV] = generation
    if pytest_run:
        environment[ACTIVE_TEST_ENV] = str(active_path)
    if acceptance:
        _acceptance_environment(run.root, environment)
    scratch_log_dir = (
        Path(tempfile.mkdtemp(prefix="number-compiler-child-log-"))
        if run.durable
        else None
    )
    scratch_log = (
        scratch_log_dir / "output.log"
        if scratch_log_dir is not None
        else run.path / f"{name}.log"
    )
    try:
        result = run_guarded(
            command,
            output=scratch_log,
            cwd=run.root,
            timeout=policy.timeout_seconds,
            memory_bytes=memory_bytes,
            environment=environment,
            output_bytes=output_limit_bytes,
            active_test_path=active_path if pytest_run else None,
            active_test_paths=worker_active_paths,
            active_test_timeout=PYTHON_TEST_SECONDS if pytest_context else None,
            progress_watchdog=progress_watchdog,
            contain_orphans=progress_watchdog is not None,
        )
    except GuardLockBusy as error:
        result = error.result(memory_bytes)
        record_fields = {**(record_fields or {}), "child_started": False}
    except KeyboardInterrupt as error:
        record_guard_interruption(run, name, before, str(error), acceptance=acceptance)
        if acceptance:
            raise PreserveAcceptanceCheckoutError(
                f"cleanup could not be confirmed for {name}; preserving checkout "
                f"at {run.root}"
            ) from error
        raise
    from devtools.checks.release_budget import retirement_clock

    with retirement_clock() if result.outcome != "completed" else nullcontext():
        after = git_source(run.root).as_dict()
    git_revision_stable = _git_revision_stable(before, after)
    git_stable = _git_stable_for_mode(before, after, acceptance=acceptance)
    promoted_log_sha256: str | None = None
    if scratch_log_dir is not None and result.log_omitted:
        if (
            result.log_complete is not True
            or result.output_bytes != 0
            or result.log_sha256 != EMPTY_LOG_SHA256
            or scratch_log.exists()
            or scratch_log.is_symlink()
        ):
            raise ValueError("invalid empty guarded output receipt")
        scratch_log_dir.rmdir()
        if (
            result.outcome == "completed"
            and result.cleanup_confirmed
            and (not acceptance or git_stable)
        ):
            promoted_log_sha256 = result.log_sha256
    if (
        scratch_log_dir is not None
        and not result.log_omitted
        and result.outcome == "completed"
        and result.cleanup_confirmed
        and (not acceptance or git_stable)
    ):
        from devtools.checks.durable_receipts import read_validated_scratch

        _data, expected_sha256 = read_validated_scratch(scratch_log, output_limit_bytes)
        promoted_log_sha256 = run.promote_scratch(
            f"{name}.log", scratch_log, output_limit_bytes, expected_sha256
        )
        scratch_log.unlink()
        scratch_log_dir.rmdir()
    record: dict[str, object] = {
        **asdict(result),
        "process_outcome": result.outcome,
        "promoted_log_sha256": promoted_log_sha256,
        "scratch_log": str(scratch_log)
        if scratch_log_dir is not None
        and promoted_log_sha256 is None
        and not result.log_omitted
        else None,
        "name": name,
        "command": list(command),
        "policy_version": POLICY_VERSION,
        "timeout_seconds": policy.timeout_seconds,
        "memory_bytes": policy.memory_bytes,
        "output_limit_bytes": output_limit_bytes,
        "git_source_before": before,
        "git_source_after": after,
        "git_revision_stable": git_revision_stable,
        "git_state_stable_for_mode": git_stable,
        "evidence_mode": "acceptance" if acceptance else "development",
        "proof_generation": generation,
        **(record_fields or {}),
    }
    policy_handoff.bind_report(run, record)
    proof_index_handoff.bind_report(run, name, record)
    if progress_watchdog is not None:
        record["session_watchdog"] = progress_watchdog.report()
    if active_path.is_file():
        try:
            record["active_test_at_termination"] = json.loads(
                active_path.read_text(encoding="utf-8")
            )
        except (OSError, json.JSONDecodeError):
            record["active_test_at_termination"] = {"status": "unreadable"}
        active_path.unlink()
    else:
        record["active_test_at_termination"] = None
    if worker_active_paths:
        record["worker_active_paths"] = [
            str(path) for path in worker_active_paths if path.is_file()
        ]
    instrumentation_ok = True
    if pytest_run:
        timing = phase_summary(timing_path)
        record["pytest_timing"] = timing
        record["pytest_timing_path"] = str(timing_path)
        instrumentation_ok = timing["complete"] is True
        record["instrumentation_complete"] = instrumentation_ok
        if result.outcome == "completed" and not instrumentation_ok:
            record["outcome"] = "instrumentation_failed"
            record["detail"] = "pytest phase evidence is incomplete or truncated"
    run.write_record(f"{name}.json", (json.dumps(record, indent=2) + "\n").encode())
    run.record(record)
    print(f"{name}: {record['outcome']}", flush=True)
    if acceptance and not git_stable:
        raise PreserveAcceptanceCheckoutError(
            f"acceptance source changed during {name}; aborting remaining gates; "
            f"preserving checkout at {run.root}"
        )
    if acceptance and result.cleanup_confirmed is not True:
        raise PreserveAcceptanceCheckoutError(
            f"descendant cleanup was not confirmed for {name}; aborting remaining "
            f"gates and preserving checkout at {run.root}"
        )
    return (
        (not acceptance or git_stable)
        and result.outcome == "completed"
        and instrumentation_ok
    )


def quality(
    run: EvidenceRun,
    *,
    acceptance: bool = False,
    workers: int | None = None,
    on_turn: Callable[[str], None] | None = None,
    source_unit: Callable[[], bool] | None = None,
    started: float | None = None,
) -> bool:
    from devtools.checks.release_budget import (
        PRE_WHEEL_SECONDS,
        pre_wheel_receipt,
        wall_budget,
    )

    start = time.monotonic() if started is None else started
    from devtools.checks.toolchain_policy import shared_quality_admission

    with (
        wall_budget(start, PRE_WHEEL_SECONDS),
        shared_quality_admission(run) as configs,
    ):
        if configs is None or not _source_checks(
            run,
            acceptance=acceptance,
            workers=workers,
            on_turn=on_turn,
            source_unit=source_unit,
            configs=configs,
        ):
            return False
    run.record(pre_wheel_receipt(start))
    return execute(
        run,
        "package",
        package_command(run.path / "package"),
        acceptance=acceptance,
    )


def _source_checks(
    run: EvidenceRun,
    *,
    acceptance: bool,
    workers: int | None,
    on_turn: Callable[[str], None] | None,
    source_unit: Callable[[], bool] | None,
    configs: tuple[Path, Path, Path],
) -> bool:
    from devtools.checks.native_quality_stages import native_quality_stages
    from devtools.checks.release_budget import wall_budget
    from devtools.checks.toolchain_policy import (
        shared_mypy_command,
        shared_ruff_commands,
    )
    from devtools.checks.validation_policy import PYTHON_SUITE_SECONDS

    violations = python_toolchain_violations(run.root)
    run.record(
        {
            "name": "python-toolchain",
            "outcome": "failed" if violations else "completed",
            "violations": list(violations),
        }
    )
    if violations:
        return False
    cheap = (
        (
            "proof-index",
            proof_index_handoff.proof_index_command(
                run.path / proof_index_handoff.PROOF_INDEX_SUMMARY_NAME,
                require_comma_release_owner=acceptance,
            ),
        ),
        *shared_ruff_commands(sys.executable, configs[0]),
        ("dependency-consistency", (sys.executable, "-m", "pip", "check")),
        ("docs", (sys.executable, "-m", "devtools.checks.docs_index")),
    )
    if workers is not None:
        from devtools.checks.quality_workers import run_quality_workers

        if not run_quality_workers(run, cheap, workers, execute, acceptance=acceptance):
            return False
        if on_turn is not None:
            on_turn("quality-independent")
    else:
        for name, command in cheap:
            if not execute(run, name, command, acceptance=acceptance):
                return False
            if on_turn is not None:
                on_turn(name)
    if not execute(
        run,
        "policy",
        (sys.executable, "-m", "devtools.checks.repository_policy"),
        acceptance=acceptance,
    ):
        return False
    if on_turn is not None:
        on_turn("policy")
    if acceptance:
        node = node_executable()
        if node is None:
            run.record(
                {
                    "name": "pyright-bundled-verify",
                    "outcome": "unavailable",
                    "detail": "Node was not found",
                }
            )
            return False
        verify_command = (
            sys.executable,
            "-B",
            "-m",
            "devtools.checks.pyright_guard",
            "--worker",
            "--node",
            str(node),
            "--verify",
        )
        if not execute(run, "pyright-bundled-verify", verify_command, acceptance=True):
            return False
        if on_turn is not None:
            on_turn("pyright-bundled-verify")
    if not execute(
        run,
        "mypy",
        shared_mypy_command(sys.executable, configs[1]),
        acceptance=acceptance,
    ):
        return False
    if on_turn is not None:
        on_turn("mypy")
    with acceptance_pyright_environment(run.root) if acceptance else nullcontext():
        if not run_pyright_quality(
            run,
            execute=execute,
            acceptance=acceptance,
            config=configs[2],
            **({"on_batch": on_turn} if on_turn else {}),
        ):
            return False
    stage_start = time.monotonic()
    with wall_budget(stage_start, PYTHON_SUITE_SECONDS):
        if source_unit is not None and not source_unit():
            return False
    if source_unit is not None:
        run.record(
            {
                "name": "source-admission",
                "outcome": "completed",
                "limit_seconds": PYTHON_SUITE_SECONDS,
                "wall_seconds": time.monotonic() - stage_start,
            }
        )
    if on_turn is not None:
        on_turn("source-admission")
    if not native_quality_stages(
        run,
        execute,
        acceptance=acceptance,
        **({"on_shard": on_turn} if on_turn else {}),
    ):
        return False
    if on_turn is not None:
        on_turn("native-quality")
    return True


def pytest_suite(
    run: EvidenceRun,
    suite: str,
    selectors: tuple[str, ...] = (),
    *,
    acceptance: bool = False,
    profile: bool = False,
    unit_only: bool = False,
    workers: int | None = None,
    timings: tuple[Path, ...] = (),
) -> bool:
    try:
        selected, mark = pytest_selection(suite, selectors, unit_only=unit_only)
    except ValueError as error:
        run.record(
            {"name": f"{suite}-selection", "outcome": "rejected", "detail": str(error)}
        )
        return False
    policy = PYTHON_TEST if len(selected) == 1 and "::" in selected[0] else PYTHON_SUITE
    if workers is not None or suite in ("all", "exhaustive"):
        return run_pytest_workers(
            run,
            suite,
            selected,
            mark,
            workers or MAX_WORKERS,
            policy,
            acceptance,
            execute=execute,
            timings=timings,
        )
    command = pytest_command(run.path, suite, selected, mark, profile=profile)
    if not execute(
        run,
        suite,
        command,
        policy,
        acceptance=acceptance,
        pytest_run=True,
    ):
        return False
    xml = run.path / f"{suite}.xml"
    evidence_detail: object = "JUnit manifest and outcomes match"
    try:
        if suite == "serial-baseline":
            report = validate_serial_release(
                xml,
                run.root,
                require_clean=acceptance,
                require_acceptance=acceptance,
                require_acceptance_verified=False,
            )
            if not report["serial_time_gate_passed"]:
                raise ValueError("full suite exceeds the 300-second limit")
            evidence_detail = report
        else:
            validate_evidence(
                xml,
                run.root,
                require_clean=acceptance,
                require_acceptance=acceptance,
                require_acceptance_verified=False,
            )
        run.record(
            {
                "name": f"{suite}-evidence",
                "outcome": "validated",
                "detail": evidence_detail,
            }
        )
    except (ValueError, OSError) as error:
        return reject_test_evidence(run, suite, error)
    return True


def proofs(
    run: EvidenceRun,
    executable: str,
    sessions: tuple[str, ...],
    *,
    acceptance: bool = False,
) -> bool:
    from devtools.checks.release_proofs import check_proofs

    return check_proofs(
        run,
        executable,
        sessions,
        acceptance=acceptance,
        execute=execute,
        theory_root=isabelle_root(run.root),
    )


def comma_release_export(run: EvidenceRun, executable: str) -> bool:
    """Compare both checked Comma exports against their packaged bytes."""
    from devtools.checks.release_export_catalog import comma_source_exports

    return all(
        export.check(run, executable, execute, acceptance=True)
        for export in comma_source_exports()
    )


def run_release(
    root: Path,
    repository: Path,
    options: argparse.Namespace,
    acceptance: bool,
) -> tuple[int, EvidenceRun]:
    output_dir = options.output_dir
    durable_lane = acceptance and options.suite in (
        "all",
        "python",
        "proof-release",
        "join",
    )
    if durable_lane:
        from devtools.checks.durable_receipts import (
            ensure_private_run_store,
            require_durable_receipt_root,
        )

        store = ensure_private_run_store(repository)
        output_dir = require_durable_receipt_root(
            output_dir
            if output_dir is not None
            else store / default_evidence_directory(repository).name,
            repository,
        )
        if output_dir.parent != store:
            raise ValueError("release output must be a direct durable run-store child")
    elif acceptance:
        output_dir = (
            output_dir.resolve()
            if output_dir is not None
            else default_evidence_directory(repository)
        )
    if acceptance and output_dir is not None and output_dir.is_relative_to(root):
        raise ValueError("acceptance output must be outside its temporary worktree")
    comma_stage = getattr(options, "comma_stage", None)
    lane = options.suite
    bounded = getattr(options, "bounded_shards", False)
    full_python = lane in ("all", "python")
    with (
        ExitStack() as slots,
        EvidenceRun(
            root=root,
            output_dir=output_dir,
            command=tuple(sys.orig_argv),
            limits=evidence_limits(),
            evidence_mode="acceptance" if acceptance else "development",
            durable_repository=repository if durable_lane else None,
        ) as run,
    ):
        if incoming := getattr(options, "incoming", None):
            run.record(dict(name="main-commit-policy", outcome="verified", **incoming))
        passed = True
        turn_fd = getattr(options, "python_turn_fd", None)
        on_turn: Callable[[str], None] | None = None
        if turn_fd is not None:
            from devtools.checks.python_cooperative import PythonTurn

            on_turn = PythonTurn(run, repository, turn_fd)
        lock = getattr(options, "landing_lock", None)
        if lock is not None:
            from devtools.checks.release_budget import landing_slot

            def acquire_after_policy(boundary: str) -> None:
                if boundary == "policy":
                    slots.enter_context(landing_slot(lock))

            on_turn = acquire_after_policy
        from devtools.checks.document_acceptance import (
            check_documents,
            join_documents,
            stage_inputs,
        )

        if acceptance and lane == "python":
            from devtools.checks.pytest_commands import RELEASE_MARK

            record_lane_contract(
                run,
                "python",
                details={
                    "scope": "full",
                    "policy_inputs": {"limits": evidence_limits()},
                    **({"pytest_mode": "bounded"} if bounded else {}),
                    "pytest_suite": "all",
                    "pytest_selectors": ["tests"],
                    "pytest_mark": RELEASE_MARK,
                    "stage_inputs": stage_inputs(root, "python", "") if bounded else {},
                    "quality_workers": options.workers or MAX_WORKERS,
                    "pytest_workers": options.workers or MAX_WORKERS,
                },
            )
        if acceptance and lane == "proof-release":
            record_lane_contract(
                run,
                "proofs",
                details={
                    "scope": "full",
                    "policy_inputs": {"limits": evidence_limits()},
                    "session_selection": "all registered release roots",
                    "stage_inputs": stage_inputs(root, "proofs", options.isabelle),
                },
            )
        if lane == "join":
            try:
                if getattr(options, "document_only", False):
                    passed = check_documents(run, options.isabelle, execute)
                    if passed:
                        join_documents(
                            run,
                            repository,
                            options.python_receipt,
                            options.proof_receipt,
                            options.isabelle,
                        )
                else:
                    join_release_lanes(
                        run, repository, options.python_receipt, options.proof_receipt
                    )
            except (OSError, RuntimeError, ValueError) as error:
                run.record(
                    {
                        "name": "release-lane-join",
                        "outcome": "rejected",
                        "detail": str(error),
                    }
                )
                passed = False
        if comma_stage is not None:
            from devtools.checks.comma_stages import check_stage

            run.record(
                {"name": "comma-stage", "stage": comma_stage, "outcome": "selected"}
            )
            passed = check_stage(run, comma_stage, options.isabelle)
        if full_python or lane == "quality":
            workers = getattr(options, "workers", None)
            if full_python and workers is None:
                workers = MAX_WORKERS
            from devtools.checks.pytest_installed_turns import run_source_unit

            def source_unit() -> bool:
                return run_source_unit(
                    run, execute, options.workers or MAX_WORKERS, tuple(options.timings)
                )

            passed = passed and quality(
                run,
                acceptance=acceptance,
                workers=workers,
                on_turn=on_turn,
                started=getattr(options, "release_started", None),
                source_unit=source_unit if full_python and acceptance else None,
            )
        if not passed and (full_python or lane == "quality"):
            run.finish("failed")
            print(run.path)
            return 1, run
        if lane == "proof-preflight":
            from devtools.checks.isabelle_preflight import proof_cache_preflight

            passed = proof_cache_preflight(
                run, options.isabelle, tuple(options.session), execute
            )
        if lane == "native-quality":
            from devtools.checks.native_quality_stages import native_quality_stages

            passed = (
                native_quality_stages(run, execute, acceptance=acceptance) and passed
            )
        if bounded:
            from devtools.checks.pytest_installed_turns import bounded_python_lane

            if not acceptance or lane != "python":
                raise ValueError("bounded shards require the Python acceptance lane")
            passed = passed and bounded_python_lane(
                run,
                execute,
                options.workers or MAX_WORKERS,
                tuple(options.timings),
                on_turn,
                tuple(getattr(options, "reuse_python", ())),
            )
        elif full_python or lane in ("unit", "p0", "exhaustive", "serial-baseline"):
            with acceptance_native(
                run,
                execute,
                enabled=acceptance
                and (full_python or (lane == "unit" and not options.select)),
                installed_pair=lane == "python",
            ) as native_ready:
                passed = native_ready and passed
                passed = passed and (
                    pytest_suite(
                        run,
                        "all" if full_python else lane,
                        tuple(options.select),
                        acceptance=acceptance,
                        profile=getattr(options, "profile", False),
                        unit_only=getattr(options, "unit_only", False),
                        workers=getattr(options, "workers", None),
                        timings=tuple(getattr(options, "timings", ())),
                    )
                    and passed
                )
        if passed and lane in ("proofs", "proof-release", "all"):
            proof_passed = proofs(
                run,
                options.isabelle,
                tuple(options.session),
                acceptance=acceptance,
            )
            passed = proof_passed and passed
            if proof_passed:
                from devtools.checks.release_export_catalog import (
                    comma_entry_export,
                    family_release_exports,
                )

                for export_receipt in family_release_exports():
                    if not passed:
                        break
                    if not options.session or export_receipt.session in options.session:
                        passed = (
                            export_receipt.check(
                                run, options.isabelle, execute, acceptance=acceptance
                            )
                            and passed
                        )
                entry = comma_entry_export()
                if passed and options.session and entry.session in options.session:
                    passed = (
                        entry.check(
                            run, options.isabelle, execute, acceptance=acceptance
                        )
                        and passed
                    )
            if passed and acceptance and lane in ("all", "proof-release"):
                passed = comma_release_export(run, options.isabelle) and passed
        run.finish("completed" if passed else "failed")
        print(run.path)
        status = 0 if passed and run.manifest["outcome"] == "completed" else 1
    return status, run


def interrupted(number: int, frame: FrameType | None) -> None:
    raise KeyboardInterrupt(f"received signal {number}")


def main() -> int:
    started = time.monotonic()
    if sys.argv[1:2] == ["landing"]:
        from devtools.checks.main_landing import main as landing

        del sys.argv[1]
        landing()
        raise RuntimeError("landing command did not start")
    if sys.argv[1:2] == ["seal-verify"]:
        from devtools.checks.seal_verification import main as verify_seal

        if not guard_context_is_live(os.environ):
            raise ValueError("seal verification requires a live process guard")
        return verify_seal(sys.argv[2:])
    if sys.argv[1:2] == ["detached"]:
        from devtools.checks.detached_release import main as detached

        return detached(sys.argv[2:])
    if sys.argv[1:2] == ["mini-seal"]:
        from devtools.checks.mini_seal import main as mini_seal

        mini_seal(sys.argv[2:])
        return 0
    if sys.argv[1:2] == ["linux-smoke"]:
        from devtools.checks.linux_release_smoke import main as linux_smoke

        return linux_smoke(sys.argv[2:])
    parser = release_parser(__doc__)
    options = parser.parse_args()
    options.release_started = started
    if options.expect_python is not None:
        actual_python = platform.python_version()
        if actual_python != options.expect_python:
            parser.error(
                f"expected Python {options.expect_python}, got {actual_python} "
                f"from {sys.executable}"
            )
    if options.landing_cache and (
        options.isabelle_cache is None
        or options.suite not in ("proofs", "proof-preflight", "proof-release")
    ):
        parser.error("--landing-cache requires a cached proof gate")
    if options.isabelle_cache is not None and not options.acceptance:
        parser.error("--isabelle-cache requires --acceptance")
    if options.worker_plan is not None:
        from devtools.checks.pytest_plan import run_plan

        if not guard_context_is_live(os.environ):
            parser.error("worker plans require the release runner's live guard")
        try:
            request = json.loads(options.worker_plan.read_text(encoding="utf-8"))
            if options.junitxml is not None:
                return run_plan(request, options.junitxml)
            from devtools.checks.quality_workers import run_quality_plan

            return run_quality_plan(
                request, options.worker_plan.parent / "quality-workers"
            )
        except (OSError, RuntimeError, ValueError) as error:
            print(f"pytest worker plan failed: {error}", file=sys.stderr)
            return 1
    validate_release_options(parser, options)
    from devtools.checks.release_budget import release_scratch

    previous = signal.signal(signal.SIGTERM, interrupted)
    repository = repository_root().resolve()
    acceptance_run: EvidenceRun | None = None
    scratch = ExitStack()
    try:
        if options.acceptance and (
            options.suite in ("python", "proof-release", "join", "all")
            or options.landing_cache
        ):
            from devtools.checks.main_landing import landing_identity

            options.incoming = landing_identity(
                repository, git_source(repository).commit
            )
        if options.acceptance and options.suite in ("python", "proof-release"):
            validate_lane_output_path(options.output_dir, repository)
        if options.acceptance and options.suite in (
            "python",
            "all",
            "proof-release",
            "join",
        ):
            scratch.enter_context(release_scratch(repository))
        if options.acceptance or options.comma_stage in ("kernel", "export", "release"):
            if options.isabelle_cache is None:
                with acceptance_checkout(repository) as checkout:
                    status, acceptance_run = run_release(
                        checkout, repository, options, True
                    )
            else:
                from devtools.checks.isabelle_cache import isabelle_cache

                with isabelle_cache(
                    repository,
                    options.isabelle_cache,
                    landing=options.landing_cache
                    or options.suite == "proof-release"
                    or options.document_only,
                ) as cache:
                    previous_home = os.environ.get("USER_HOME")
                    os.environ["USER_HOME"] = str(cache.home)
                    try:
                        with acceptance_checkout(
                            repository, cache.root, stable_name=True
                        ) as checkout:
                            if (
                                git_source(checkout) != cache.source
                                or git_source(repository) != cache.source
                            ):
                                raise ValueError(
                                    "Isabelle cache source changed before validation"
                                )
                            status, acceptance_run = run_release(
                                checkout, repository, options, True
                            )
                    finally:
                        if previous_home is None:
                            os.environ.pop("USER_HOME", None)
                        else:
                            os.environ["USER_HOME"] = previous_home
                    steps = acceptance_run.manifest["steps"]
                    if not is_object_list_instance(steps) or any(
                        not is_object_dictionary(step)
                        or (
                            "cleanup_confirmed" in step
                            and step["cleanup_confirmed"] is not True
                        )
                        for step in steps
                    ):
                        raise ValueError("Isabelle cache cleanup was not confirmed")
                    cache.retire()
            assert acceptance_run is not None
            if (
                status == 0
                and options.comma_stage is None
                and options.suite != "proof-preflight"
            ):
                acceptance_run.mark_acceptance_complete()
                if options.suite == "python":
                    if options.bounded_shards:
                        issue_lane_origin(
                            repository,
                            acceptance_run.path,
                            "python",
                            owner=acceptance_run,
                        )
                    else:
                        issue_lane_origin(repository, acceptance_run.path, "python")
                elif options.suite == "proof-release":
                    issue_lane_origin(repository, acceptance_run.path, "proofs")
            return status
        status, _run_evidence = run_release(repository, repository, options, False)
        return status
    except (RuntimeError, ValueError, OSError) as error:
        if options.acceptance and acceptance_run is not None:
            acceptance_run.mark_acceptance_failed(str(error))
        print(f"validation failed: {error}", file=sys.stderr)
        return 1
    finally:
        if acceptance_run is not None:
            acceptance_run.close_durable()
        scratch.close()
        signal.signal(signal.SIGTERM, previous)


if __name__ == "__main__":
    raise SystemExit(main())
