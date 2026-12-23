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
from contextlib import nullcontext
from dataclasses import asdict
from pathlib import Path
from types import FrameType
from uuid import uuid4

from devtools.benchmarks.pytest_timing import phase_summary
from devtools.checks import policy_report_handoff as policy_handoff
from devtools.checks import proof_index_report_handoff as proof_index_handoff
from devtools.checks.acceptance_native import acceptance_native
from devtools.checks.isabelle_proof_progress import (
    ProofProgressFile,
    profile_log_path,
    proof_progress_mode,
)
from devtools.checks.isabelle_session_inventory import (
    ISABELLE_TOOL_ENVIRONMENT,
    check_proof_session_inventories,
)
from devtools.checks.isabelle_session_watchdog import (
    IsabelleSessionWatchdog,
    session_build_summary,
)
from devtools.checks.process_guard import (
    DEADLINE_ENV,
    MEMORY_BUDGET_ENV,
    PROOF_GENERATION_ENV,
    GuardLockBusy,
    guard_context_is_live,
    run_guarded,
)
from devtools.checks.pyright_policy import npm_install_command
from devtools.checks.pyright_runner import (
    acceptance_pyright_environment,
    run_pyright_quality,
)
from devtools.checks.pytest_commands import pytest_command as pytest_command
from devtools.checks.pytest_plan import run_pytest_workers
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
    ISABELLE_SESSION_SECONDS,
    POLICY_VERSION,
    PYTEST_RUNNER_ENV,
    PYTHON_COMMAND,
    PYTHON_SUITE,
    PYTHON_TEST,
    PYTHON_TEST_SECONDS,
    ExecutionPolicy,
    evidence_limits,
    isabelle_policy,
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
    after = git_source(run.root).as_dict()
    git_revision_stable = _git_revision_stable(before, after)
    git_stable = _git_stable_for_mode(before, after, acceptance=acceptance)
    promoted_log_sha256: str | None = None
    if (
        scratch_log_dir is not None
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
        if scratch_log_dir is not None and promoted_log_sha256 is None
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
) -> bool:
    from devtools.checks.native_quality_stages import native_quality_stages

    violations = python_toolchain_violations(run.root)
    run.record(
        {
            "name": "python-toolchain",
            "outcome": "failed" if violations else "completed",
            "violations": list(violations),
        }
    )
    commands = (
        ("dependency-consistency", (sys.executable, "-m", "pip", "check")),
        ("mypy", (sys.executable, "-m", "mypy", "--python-executable", sys.executable)),
        ("ruff", (sys.executable, "-m", "ruff", "check", ".")),
        ("format", (sys.executable, "-m", "ruff", "format", "--check", ".")),
        *(
            (name, (sys.executable, "-m", f"devtools.checks.{module}"))
            for name, module in (
                ("policy", "repository_policy"),
                ("docs", "docs_index"),
            )
        ),
        (
            "proof-index",
            proof_index_handoff.proof_index_command(
                run.path / proof_index_handoff.PROOF_INDEX_SUMMARY_NAME,
                require_comma_release_owner=acceptance,
            ),
        ),
    )
    passed = not violations
    if acceptance:
        try:
            install_command = npm_install_command(run.root)
        except (OSError, RuntimeError, ValueError) as error:
            run.record(
                {
                    "name": "pyright-locked-install",
                    "outcome": "unavailable",
                    "detail": str(error),
                }
            )
            passed = False
        else:
            passed = (
                execute(run, "pyright-locked-install", install_command, acceptance=True)
                and passed
            )
            if passed and on_turn is not None:
                on_turn("pyright-locked-install")
    if workers is not None:
        from devtools.checks.quality_workers import (
            INDEPENDENT_QUALITY,
            run_quality_workers,
        )

        independent = tuple(
            command for command in commands if command[0] in INDEPENDENT_QUALITY
        )
        passed = (
            run_quality_workers(
                run, independent, workers, execute, acceptance=acceptance
            )
            and passed
        )
        if passed and on_turn is not None:
            on_turn("quality-independent")
        commands = tuple(
            command for command in commands if command[0] not in INDEPENDENT_QUALITY
        )
    for name, command in commands:
        passed = execute(run, name, command, acceptance=acceptance) and passed
        if passed and on_turn is not None:
            on_turn(name)
        if name == "mypy":
            with (
                acceptance_pyright_environment(run.root)
                if acceptance
                else nullcontext()
            ):
                passed = (
                    run_pyright_quality(
                        run,
                        execute=execute,
                        acceptance=acceptance,
                        **({"on_batch": on_turn} if passed and on_turn else {}),
                    )
                    and passed
                )
    passed = (
        native_quality_stages(
            run,
            execute,
            acceptance=acceptance,
            **({"on_shard": on_turn} if passed and on_turn else {}),
        )
        and passed
    )
    if passed and on_turn is not None:
        on_turn("native-quality")
    package = (
        sys.executable,
        "-m",
        "devtools.checks.package_release",
        "--output-dir",
        str(run.path / "package"),
    )
    return execute(run, "package", package, acceptance=acceptance) and passed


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
        run.record(
            {"name": f"{suite}-evidence", "outcome": "rejected", "detail": str(error)}
        )
        print(f"{suite} evidence rejected: {error}", file=sys.stderr)
        return False
    return True


def proofs(
    run: EvidenceRun,
    executable: str,
    sessions: tuple[str, ...],
    *,
    acceptance: bool = False,
) -> bool:
    from devtools.checks.isabelle_preflight import observe_isabelle_version
    from devtools.checks.isabelle_registry import select_proof_sessions

    if not observe_isabelle_version(run, executable, execute, acceptance=acceptance):
        return False

    try:
        declared, requested, selection = select_proof_sessions(
            isabelle_root(run.root), sessions
        )
    except (OSError, ValueError) as error:
        run.record(
            {"name": "proof-registration", "outcome": "rejected", "detail": str(error)}
        )
        return False
    inventories = check_proof_session_inventories(
        run,
        executable,
        selection,
        declared,
        requested,
        execute=execute,
        acceptance=acceptance,
    )
    if inventories is None:
        return False
    local_names = {session.name for session in declared}
    build_inventory = inventories.built
    # Preserve the active theory in the log even if the external guard must
    # terminate Poly/ML before Isabelle can write its session database.
    profile_path, profiling = profile_log_path(
        run.path, force=os.environ.get("NUMBER_COMPILER_PROOF_PROGRESS") == "detailed"
    )
    run.manifest["profile_path"] = profile_path
    run.record(
        {
            "name": "proof-profile-configuration",
            "outcome": "enabled" if profiling else "disabled",
            "profile_path": profile_path,
        }
    )
    # Coarse checkpoints use the existing diagnostic sidecar. Detailed proof
    # timing is still opt-in and the acceptance policy is independent.
    progress_mode = proof_progress_mode(os.environ)
    progress: ProofProgressFile | None = None
    progress_error: str | None = None
    if progress_mode not in {"off", "coarse", "detailed"}:
        progress_error = "unknown proof progress mode"
    elif progress_mode != "off":
        progress_id = uuid4().hex
        progress_path = run.path / f"isabelle-progress-{progress_id}.jsonl"
        try:
            with progress_path.open("x", encoding="utf-8"):
                pass
        except OSError as error:
            progress_error = str(error)
        else:
            progress = ProofProgressFile(
                progress_path,
                progress_id,
                frozenset(requested),
                frozenset(build_inventory),
            )
    run.manifest["proof_progress_mode"] = progress_mode
    run.manifest["proof_progress_path"] = str(progress.path) if progress else None
    run.record(
        {
            "name": "proof-progress-configuration",
            "outcome": "observed",
            "mode": progress_mode,
            "error": progress_error,
        }
    )
    from devtools.checks.isabelle_preflight import proof_build_command

    build_environment: tuple[str, ...] = ISABELLE_TOOL_ENVIRONMENT
    if profile_path is not None:
        build_environment = (
            *build_environment,
            f"ISABELLE_PROOF_PROFILE_LOG={profile_path}",
        )
    if progress is not None:
        build_environment = (
            *build_environment,
            f"NUMBER_COMPILER_PROOF_PROGRESS={progress_mode}",
            f"NUMBER_COMPILER_PROOF_PROGRESS_RUN={progress.progress.run_id}",
            f"NUMBER_COMPILER_PROOF_PROGRESS_PATH={progress.path}",
        )
    command = proof_build_command(executable, selection, build_environment)
    session_watchdog = IsabelleSessionWatchdog(
        build_inventory, ISABELLE_SESSION_SECONDS, proof_progress=progress
    )
    completed = execute(
        run,
        "proofs",
        command,
        isabelle_policy(len(build_inventory)),
        acceptance=acceptance,
        record_fields={
            "selected_root_sessions": list(requested),
            "session_import_inventory_count": len(inventories.imported),
            "session_import_inventory": list(inventories.imported),
            "project_import_dependency_session_count": inventories.project_import_count,
            "session_build_inventory_count": len(build_inventory),
            "session_build_inventory": list(build_inventory),
            "project_build_dependency_session_count": inventories.project_build_count,
            # Preserve the existing fields as the inventory of sessions whose
            # process work is measured by the watchdog.
            "session_inventory_count": len(build_inventory),
            "session_inventory": list(build_inventory),
            "project_dependency_session_count": inventories.project_import_count,
            "profile_path": profile_path,
            "profile_enabled": profiling,
        },
        progress_watchdog=session_watchdog,
        proof_generation=progress.progress.run_id if progress is not None else None,
    )
    watchdog_report = session_watchdog.report()
    if progress is not None:
        started_sessions = watchdog_report["started_sessions"]
        observed = (
            [name for name in started_sessions if isinstance(name, str)]
            if is_object_list_instance(started_sessions)
            else []
        )
        active_sessions = watchdog_report["active_sessions"]
        active_at_termination = (
            [name for name in active_sessions if isinstance(name, str)]
            if is_object_list_instance(active_sessions)
            else []
        )
        run.record(
            {
                "name": "proof-progress-summary",
                "outcome": "observed",
                "records": [
                    {
                        **progress.report(session),
                        "session_active_at_termination": session
                        in active_at_termination,
                    }
                    for session in sorted(observed)
                ],
            }
        )
    timed_out_session = watchdog_report["timed_out_session"]
    if isinstance(timed_out_session, str):
        run.record(
            {
                "name": "proof-session-duration-gate",
                "outcome": "failed",
                "session": timed_out_session,
                "elapsed_seconds": watchdog_report["timed_out_elapsed_seconds"],
                "limit_seconds": ISABELLE_SESSION_SECONDS,
                "detail": "A live Isabelle session exceeded its wall-clock limit",
            }
        )
    build_log = run.path / "proofs.log"
    try:
        summary = session_build_summary(
            build_log.read_text(encoding="utf-8"),
            build_inventory,
            succeeded=completed,
        )
        summary["local_dependency_session_count"] = inventories.project_build_count
        summary["project_import_dependency_session_count"] = (
            inventories.project_import_count
        )
        summary["project_build_dependency_session_count"] = (
            inventories.project_build_count
        )
        summary["external_session_dependencies"] = [
            name for name in build_inventory if name not in local_names
        ]
        summary["external_import_session_dependencies"] = [
            name for name in inventories.imported if name not in local_names
        ]
        run.record(
            {
                "name": "proof-build-session-summary",
                "outcome": "observed" if completed else "partial",
                **summary,
            }
        )
        if summary["over_budget_finished_sessions"]:
            run.record(
                {
                    "name": "proof-session-duration-gate",
                    "outcome": "failed",
                    "sessions": summary["over_budget_finished_sessions"],
                    "limit_seconds": ISABELLE_SESSION_SECONDS,
                    "detail": "Native proof success does not waive reported elapsed limits",
                }
            )
            return False
    except OSError as error:
        run.record(
            {
                "name": "proof-build-session-summary",
                "outcome": "unavailable",
                "detail": str(error),
                "reused_sessions": None,
            }
        )
        return False
    return completed and timed_out_session is None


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
            durable_receipt_root,
            require_durable_receipt_root,
            require_private_store,
        )

        store = durable_receipt_root(repository) / "runs"
        store.mkdir(parents=True, exist_ok=True, mode=0o700)
        require_private_store(store.parent, repository)
        require_private_store(store, repository)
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
    with EvidenceRun(
        root=root,
        output_dir=output_dir,
        command=tuple(sys.orig_argv),
        limits=evidence_limits(),
        evidence_mode="acceptance" if acceptance else "development",
        durable_repository=repository if durable_lane else None,
    ) as run:
        passed = True
        turn_fd = getattr(options, "python_turn_fd", None)
        on_turn = None
        if turn_fd is not None:
            from devtools.checks.python_cooperative import PythonTurn

            on_turn = PythonTurn(run, repository, turn_fd)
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
                },
            )
        if lane == "join":
            try:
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
            passed = (
                quality(
                    run,
                    acceptance=acceptance,
                    workers=workers,
                    **({"on_turn": on_turn} if on_turn is not None else {}),
                )
                and passed
            )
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
                passed = (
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
        if lane in ("proofs", "proof-release", "all"):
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
                    if not options.session or export_receipt.session in options.session:
                        passed = (
                            export_receipt.check(
                                run, options.isabelle, execute, acceptance=acceptance
                            )
                            and passed
                        )
                entry = comma_entry_export()
                if options.session and entry.session in options.session:
                    passed = (
                        entry.check(
                            run, options.isabelle, execute, acceptance=acceptance
                        )
                        and passed
                    )
            if proof_passed and acceptance and lane in ("all", "proof-release"):
                passed = comma_release_export(run, options.isabelle) and passed
        run.finish("completed" if passed else "failed")
        print(run.path)
        status = 0 if passed and run.manifest["outcome"] == "completed" else 1
    return status, run


def interrupted(number: int, frame: FrameType | None) -> None:
    raise KeyboardInterrupt(f"received signal {number}")


def main() -> int:
    parser = release_parser(__doc__)
    options = parser.parse_args()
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
    previous = signal.signal(signal.SIGTERM, interrupted)
    repository = repository_root().resolve()
    acceptance_run: EvidenceRun | None = None
    try:
        if options.acceptance and options.suite in ("python", "proof-release"):
            validate_lane_output_path(options.output_dir, repository)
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
                    landing=options.landing_cache or options.suite == "proof-release",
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
        signal.signal(signal.SIGTERM, previous)


if __name__ == "__main__":
    raise SystemExit(main())
