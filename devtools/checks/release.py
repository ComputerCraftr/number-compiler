"""Run repository validation under one shared, guarded execution policy."""

from __future__ import annotations

import argparse
import json
import os
import shutil
import signal
import sys
import time
from collections.abc import Mapping
from contextlib import nullcontext
from dataclasses import asdict
from pathlib import Path
from types import FrameType
from uuid import uuid4

from devtools.benchmarks.pytest_timing import phase_summary
from devtools.checks import policy_report_handoff as policy_handoff
from devtools.checks.acceptance_native import acceptance_native
from devtools.checks.isabelle_proof_progress import (
    ProofProgressFile,
    profile_log_path,
    proof_progress_mode,
)
from devtools.checks.isabelle_session_watchdog import (
    IsabelleSessionWatchdog,
    parse_session_inventory,
    session_build_summary,
)
from devtools.checks.native_proof_exports import NativeProofExport
from devtools.checks.process_guard import (
    DEADLINE_ENV,
    MEMORY_BUDGET_ENV,
    PROOF_GENERATION_ENV,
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
from devtools.checks.pytest_policy import (
    ACTIVE_TEST_ENV,
    forbidden_environment_overrides,
)
from devtools.checks.pytest_selection import P0 as P0
from devtools.checks.pytest_selection import pytest_selection as pytest_selection
from devtools.checks.release_workers import MAX_WORKERS
from devtools.checks.test_run_evidence import (
    PROVENANCE_MODE_ENV,
    pytest_environment,
    validate_evidence,
    validate_serial_release,
)
from devtools.checks.toolchain_policy import python_toolchain_violations
from devtools.checks.validation_policy import (
    ISABELLE_JAVA_OPTIONS,
    ISABELLE_JOBS,
    ISABELLE_MEMORY_BYTES,
    ISABELLE_ML_OPTIONS,
    ISABELLE_OPTIONS,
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
from devtools.git_source import acceptance_checkout, git_source
from devtools.paths import isabelle_root, repository_root
from devtools.runs import EvidenceRun, default_evidence_directory
from number_compiler.arithmetic.contracts.input_validation import (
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


def _isabelle_environment_command(
    executable: str,
    assignments: tuple[str, ...],
    arguments: tuple[str, ...],
) -> tuple[str, ...]:
    """Run an Isabelle tool after setting its environment in Isabelle's env."""
    return (executable, "env", *assignments, executable, *arguments)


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
    result = run_guarded(
        command,
        output=run.path / f"{name}.log",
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
    after = git_source(run.root).as_dict()
    git_revision_stable = _git_revision_stable(before, after)
    git_stable = _git_stable_for_mode(before, after, acceptance=acceptance)
    record: dict[str, object] = {
        **asdict(result),
        "process_outcome": result.outcome,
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
    (run.path / f"{name}.json").write_text(json.dumps(record, indent=2) + "\n")
    run.record(record)
    print(f"{name}: {record['outcome']}", flush=True)
    return (
        (not acceptance or git_stable)
        and result.outcome == "completed"
        and instrumentation_ok
    )


def quality(
    run: EvidenceRun, *, acceptance: bool = False, workers: int | None = None
) -> bool:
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
            (
                sys.executable,
                "-m",
                "devtools.checks.isabelle_proof_index",
                *(("--require-comma-release-owner",) if acceptance else ()),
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
        commands = tuple(
            command for command in commands if command[0] not in INDEPENDENT_QUALITY
        )
    for name, command in commands:
        passed = execute(run, name, command, acceptance=acceptance) and passed
        if name == "mypy":
            with (
                acceptance_pyright_environment(run.root)
                if acceptance
                else nullcontext()
            ):
                passed = (
                    run_pyright_quality(run, execute=execute, acceptance=acceptance)
                    and passed
                )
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
    from devtools.checks.isabelle_registry import discover_sessions, release_proof_roots
    from devtools.checks.isabelle_syntax import (
        session_dependency_closure,
        session_parent_closure,
    )

    if not execute(
        run,
        "isabelle-version",
        (executable, "version"),
        ExecutionPolicy(ISABELLE_SESSION_SECONDS, ISABELLE_MEMORY_BYTES),
        acceptance=acceptance,
        record_fields={"tool": "isabelle"},
    ):
        return False
    try:
        version_text = (
            (run.path / "isabelle-version.log").read_text(encoding="utf-8").strip()
        )
    except OSError as error:
        run.record(
            {
                "name": "isabelle-version-observation",
                "outcome": "unavailable",
                "detail": str(error),
            }
        )
        return False
    if not version_text:
        run.record(
            {
                "name": "isabelle-version-observation",
                "outcome": "unavailable",
                "detail": "selected executable returned no version text",
            }
        )
        return False
    run.record(
        {
            "name": "isabelle-version-observation",
            "outcome": "observed",
            "tool_versions": {"isabelle": version_text},
        }
    )

    theory_root = isabelle_root(run.root)
    declared = discover_sessions(theory_root)
    explicit = tuple(dict.fromkeys(sessions))
    requested = explicit or release_proof_roots(declared)
    if not requested:
        raise ValueError("no release proof roots selected")
    import_closure = session_dependency_closure(declared, requested)
    build_closure = session_parent_closure(declared, requested)
    local_names = {session.name for session in declared}
    selection = (
        ("-D", str(theory_root))
        if not explicit and set(requested) == local_names
        else ("-d", str(theory_root), *requested)
    )
    tool_environment = (
        "env",
        f"ISABELLE_TOOL_JAVA_OPTIONS={ISABELLE_JAVA_OPTIONS}",
        f"ML_OPTIONS={ISABELLE_ML_OPTIONS}",
    )
    import_inventory_command = _isabelle_environment_command(
        executable,
        tool_environment[1:],
        ("sessions", *selection),
    )
    if not execute(
        run,
        "proof-session-inventory",
        import_inventory_command,
        ExecutionPolicy(ISABELLE_SESSION_SECONDS, ISABELLE_MEMORY_BYTES),
        acceptance=acceptance,
        record_fields={
            "inventory_request": list(selection),
            "inventory_scope": "imports_graph",
        },
    ):
        return False
    inventory_log = run.path / "proof-session-inventory.log"
    try:
        import_inventory = parse_session_inventory(
            inventory_log.read_text(encoding="utf-8"), import_closure
        )
        unexpected = sorted((set(import_inventory) & local_names) - set(import_closure))
        if unexpected:
            raise ValueError(
                "native Isabelle imports inventory included unselected project sessions: "
                + ", ".join(unexpected)
            )
    except (OSError, ValueError) as error:
        run.record(
            {
                "name": "proof-session-import-inventory-parse",
                "outcome": "rejected",
                "detail": str(error),
            }
        )
        return False
    run.record(
        {
            "name": "proof-session-import-inventory-parse",
            "outcome": "accepted",
            "inventory_scope": "imports_graph",
            "native_inventory": list(import_inventory),
            "required_project_sessions": list(import_closure),
        }
    )

    build_inventory_command = _isabelle_environment_command(
        executable,
        tool_environment[1:],
        ("sessions", "-b", *selection),
    )
    if not execute(
        run,
        "proof-session-build-inventory",
        build_inventory_command,
        ExecutionPolicy(ISABELLE_SESSION_SECONDS, ISABELLE_MEMORY_BYTES),
        acceptance=acceptance,
        record_fields={
            "inventory_request": list(selection),
            "inventory_scope": "build_graph",
        },
    ):
        return False
    build_inventory_log = run.path / "proof-session-build-inventory.log"
    try:
        build_inventory = parse_session_inventory(
            build_inventory_log.read_text(encoding="utf-8"), build_closure
        )
        unexpected = sorted((set(build_inventory) & local_names) - set(build_closure))
        if unexpected:
            raise ValueError(
                "native Isabelle build inventory included unselected project sessions: "
                + ", ".join(unexpected)
            )
    except (OSError, ValueError) as error:
        run.record(
            {
                "name": "proof-session-build-inventory-parse",
                "outcome": "rejected",
                "detail": str(error),
            }
        )
        return False
    run.record(
        {
            "name": "proof-session-build-inventory-parse",
            "outcome": "accepted",
            "inventory_scope": "build_graph",
            "native_inventory": list(build_inventory),
            "required_project_sessions": list(build_closure),
        }
    )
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
    build = [executable, "build", "-v", "-b", "-j", str(ISABELLE_JOBS)]
    for option in ISABELLE_OPTIONS:
        build.extend(("-o", option))
    build.extend(selection)
    build_environment: tuple[str, ...] = tool_environment[1:]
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
    command = _isabelle_environment_command(
        executable, build_environment, tuple(build[1:])
    )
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
            "session_import_inventory_count": len(import_inventory),
            "session_import_inventory": list(import_inventory),
            "project_import_dependency_session_count": len(import_closure),
            "session_build_inventory_count": len(build_inventory),
            "session_build_inventory": list(build_inventory),
            "project_build_dependency_session_count": len(build_closure),
            # Preserve the existing fields as the inventory of sessions whose
            # process work is measured by the watchdog.
            "session_inventory_count": len(build_inventory),
            "session_inventory": list(build_inventory),
            "project_dependency_session_count": len(import_closure),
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
        summary["local_dependency_session_count"] = len(build_closure)
        summary["project_import_dependency_session_count"] = len(import_closure)
        summary["project_build_dependency_session_count"] = len(build_closure)
        summary["external_session_dependencies"] = [
            name for name in build_inventory if name not in local_names
        ]
        summary["external_import_session_dependencies"] = [
            name for name in import_inventory if name not in local_names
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
    from devtools.checks.comma_source_cycle_index import (
        SOURCE_CYCLE_NATIVE_EXPORT,
        verify_source_cycle_native_export,
    )
    from devtools.checks.comma_source_entry_export import (
        comma_source_entry_native_export,
    )
    from number_compiler.sequences.comma.source_cycle_store import (
        SOURCE_CYCLE_ASSET,
        SOURCE_CYCLE_SESSION,
        SOURCE_CYCLE_THEOREM,
    )

    source = NativeProofExport(
        "comma",
        SOURCE_CYCLE_SESSION,
        SOURCE_CYCLE_THEOREM,
        SOURCE_CYCLE_NATIVE_EXPORT,
        SOURCE_CYCLE_ASSET,
        verify_source_cycle_native_export,
    )
    return source.check(
        run, executable, execute, acceptance=True
    ) and comma_source_entry_native_export().check(
        run, executable, execute, acceptance=True
    )


def _run(
    root: Path,
    repository: Path,
    options: argparse.Namespace,
    acceptance: bool,
) -> tuple[int, EvidenceRun]:
    output_dir = options.output_dir
    if acceptance:
        output_dir = (
            output_dir.resolve()
            if output_dir is not None
            else default_evidence_directory(repository)
        )
    if acceptance and output_dir is not None and output_dir.is_relative_to(root):
        raise ValueError("acceptance output must be outside its temporary worktree")
    comma_stage = getattr(options, "comma_stage", None)
    with EvidenceRun(
        root=root,
        output_dir=output_dir,
        command=tuple(sys.orig_argv),
        limits=evidence_limits(),
        evidence_mode="acceptance" if acceptance else "development",
    ) as run:
        passed = True
        if comma_stage is not None:
            from devtools.checks.comma_stages import check_stage

            run.record(
                {"name": "comma-stage", "stage": comma_stage, "outcome": "selected"}
            )
            passed = check_stage(run, comma_stage, options.isabelle)
        if options.suite in ("quality", "all"):
            workers = getattr(options, "workers", None)
            if options.suite == "all" and workers is None:
                workers = MAX_WORKERS
            passed = quality(run, acceptance=acceptance, workers=workers) and passed
        if options.suite in ("unit", "p0", "all", "exhaustive", "serial-baseline"):
            with acceptance_native(
                run, execute, enabled=acceptance and options.suite == "all"
            ) as native_ready:
                passed = native_ready and passed
                passed = (
                    pytest_suite(
                        run,
                        options.suite,
                        tuple(options.select),
                        acceptance=acceptance,
                        profile=getattr(options, "profile", False),
                        unit_only=getattr(options, "unit_only", False),
                        workers=getattr(options, "workers", None),
                        timings=tuple(getattr(options, "timings", ())),
                    )
                    and passed
                )
        if acceptance and options.suite == "all" and not passed:
            run.record(
                {
                    "name": "proofs",
                    "outcome": "blocked",
                    "detail": "Complete release acceptance requires passing source and package gates",
                }
            )
        elif options.suite in ("proofs", "all"):
            proof_passed = proofs(
                run,
                options.isabelle,
                tuple(options.session),
                acceptance=acceptance,
            )
            passed = proof_passed and passed
            if proof_passed:
                from devtools.checks.antihydra_arithmetic_export import (
                    antihydra_arithmetic_native_export,
                )
                from devtools.checks.antihydra_physical_export import (
                    antihydra_physical_native_export,
                )
                from devtools.checks.comma_source_entry_export import (
                    comma_source_entry_native_export,
                )
                from devtools.checks.fermat_source_exports import (
                    fermat_four_native_export,
                    fermat_tripling_native_export,
                )

                for export_receipt in (
                    fermat_four_native_export(),
                    fermat_tripling_native_export(),
                    antihydra_arithmetic_native_export(),
                    antihydra_physical_native_export(),
                ):
                    if not options.session or export_receipt.session in options.session:
                        passed = (
                            export_receipt.check(
                                run, options.isabelle, execute, acceptance=acceptance
                            )
                            and passed
                        )
                entry = comma_source_entry_native_export()
                if options.session and entry.session in options.session:
                    passed = (
                        entry.check(
                            run, options.isabelle, execute, acceptance=acceptance
                        )
                        and passed
                    )
            if proof_passed and acceptance and options.suite == "all":
                passed = comma_release_export(run, options.isabelle) and passed
        run.finish("completed" if passed else "failed")
        print(run.path)
        status = 0 if passed and run.manifest["outcome"] == "completed" else 1
    return status, run


def interrupted(number: int, frame: FrameType | None) -> None:
    raise KeyboardInterrupt(f"received signal {number}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--suite",
        choices=(
            "quality",
            "unit",
            "proofs",
            "p0",
            "all",
            "exhaustive",
            "serial-baseline",
        ),
    )
    mode.add_argument("--worker-plan", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--junitxml", type=Path, help=argparse.SUPPRESS)
    parser.add_argument(
        "--workers",
        type=int,
        choices=range(1, MAX_WORKERS + 1),
        help="maximum workers for guarded independent checks",
    )
    mode.add_argument(
        "--comma-stage", choices=("source", "kernel", "export", "installed", "release")
    )
    parser.add_argument(
        "--timings",
        type=Path,
        action="append",
        default=[],
        help="prior guarded run directory for worker scheduling hints",
    )
    parser.add_argument("--output-dir", type=Path)
    parser.add_argument("--select", action="append", default=[])
    parser.add_argument(
        "--unit-only",
        action="store_true",
        help="Exclude validation-marked cases from selected unit runs",
    )
    parser.add_argument("--acceptance", action="store_true")
    parser.add_argument(
        "--isabelle-cache",
        type=Path,
        help="dedicated persistent Isabelle home and stable acceptance checkout",
    )
    parser.add_argument(
        "--profile",
        action="store_true",
        help="Profile Python calls or collect detailed Comma proof work",
    )
    parser.add_argument(
        "--isabelle",
        default=os.environ.get(
            "ISABELLE",
            shutil.which("isabelle") or "/Applications/Isabelle2026.app/bin/isabelle",
        ),
    )
    parser.add_argument("--session", action="append", default=[])
    options = parser.parse_args()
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
    if options.junitxml is not None:
        parser.error("--junitxml is reserved for the worker plan")
    if options.workers is not None and options.suite not in (
        "all",
        "unit",
        "p0",
        "exhaustive",
        "quality",
    ):
        parser.error("--workers requires --suite all, unit, p0, exhaustive, or quality")
    if options.timings and (
        options.suite not in ("all", "unit", "p0", "exhaustive")
        or (options.suite in ("unit", "p0") and options.workers is None)
    ):
        parser.error("--timings requires a pytest worker plan")
    if options.profile and options.workers is not None:
        parser.error("--profile requires a serial selection")
    if options.comma_stage is not None:
        if options.select or options.session or options.unit_only:
            parser.error("Comma stages have fixed selections")
        if options.profile:
            os.environ["NUMBER_COMPILER_PROOF_PROGRESS"] = "detailed"
    if options.unit_only and options.suite != "unit":
        parser.error("--unit-only requires --suite unit")
    if (
        options.profile
        and options.comma_stage is None
        and (options.acceptance or options.suite not in ("unit", "p0"))
    ):
        parser.error("--profile is for development Python selections only")
    if options.suite in ("unit", "p0", "all", "exhaustive", "serial-baseline"):
        forbidden = forbidden_environment_overrides(os.environ)
        if forbidden:
            parser.error(
                "pytest environment overrides are disabled: " + ", ".join(forbidden)
            )
    if options.session and options.suite not in ("proofs", "all"):
        parser.error("--session is only valid with --suite proofs or all")
    if options.select and options.suite in (
        "proofs",
        "quality",
        "all",
        "serial-baseline",
    ):
        parser.error("--select applies only to unit, exhaustive, or P0 pytest suites")
    if options.session and options.suite == "all":
        parser.error("--session cannot narrow the aggregate --suite all proof build")
    previous = signal.signal(signal.SIGTERM, interrupted)
    repository = repository_root().resolve()
    acceptance_run: EvidenceRun | None = None
    try:
        if options.acceptance or options.comma_stage in ("kernel", "export", "release"):
            if options.isabelle_cache is None:
                with acceptance_checkout(repository) as checkout:
                    status, acceptance_run = _run(checkout, repository, options, True)
            else:
                from devtools.checks.isabelle_cache import isabelle_cache

                with isabelle_cache(repository, options.isabelle_cache) as cache:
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
                            status, acceptance_run = _run(
                                checkout, repository, options, True
                            )
                    finally:
                        if previous_home is None:
                            os.environ.pop("USER_HOME", None)
                        else:
                            os.environ["USER_HOME"] = previous_home
                    steps = acceptance_run.manifest["steps"]
                    if not isinstance(steps, list) or any(
                        isinstance(step, dict)
                        and "cleanup_confirmed" in step
                        and step["cleanup_confirmed"] is not True
                        for step in steps
                    ):
                        raise ValueError("Isabelle cache cleanup was not confirmed")
                    cache.retire()
            assert acceptance_run is not None
            if status == 0 and options.comma_stage is None:
                acceptance_run.mark_acceptance_complete()
            return status
        status, _run_evidence = _run(repository, repository, options, False)
        return status
    except (RuntimeError, ValueError, OSError) as error:
        if options.acceptance and acceptance_run is not None:
            acceptance_run.mark_acceptance_failed(str(error))
        print(f"validation failed: {error}", file=sys.stderr)
        return 1
    finally:
        signal.signal(signal.SIGTERM, previous)


if __name__ == "__main__":
    raise SystemExit(main())
