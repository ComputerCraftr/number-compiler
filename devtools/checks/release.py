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

from devtools.checks import policy_report_handoff as policy_handoff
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
from devtools.checks.process_guard import (
    DEADLINE_ENV,
    MEMORY_BUDGET_ENV,
    PROOF_GENERATION_ENV,
    run_guarded,
)
from devtools.checks.pyright_policy import npm_install_command
from devtools.checks.pyright_runner import (
    acceptance_pyright_environment,
    run_pyright_quality,
)
from devtools.checks.pytest_policy import (
    ACTIVE_TEST_ENV,
    forbidden_environment_overrides,
)
from devtools.checks.test_run_evidence import (
    PROVENANCE_MODE_ENV,
    minimal_selectors,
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

# Canonical P0 owners. Runtime gates live with their family or shared runtime,
# while theorem/release obligations retain their proof-owner modules.
P0 = (
    "tests/api/test_comma_cli.py",
    "tests/sequences/collatz/execution/test_source_image_runtime.py",
    "tests/sequences/reverse_add/execution/test_source_image_runtime.py",
    "tests/validation/runtime/test_cross_family_runtime_reporting.py",
    "tests/hashlife/observation/test_runtime_reporting.py",
    "tests/validation/proofs/test_antihydra_release.py",
    "tests/validation/proofs/test_family_digit_cylinder_cutover.py",
    "tests/validation/proofs/test_reverse_generic_range_constructor.py",
    "tests/validation/proofs/test_reverse_temporal_publisher_cutover.py",
    "tests/validation/proofs/test_shadow_jet_primality_release.py",
    "tests/validation/proofs/reverse_add/test_symbolic_primitive_alphabet.py",
    "tests/validation/research/collatz/test_harmonic_ports.py",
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


def phase_summary(path: Path) -> dict[str, object]:
    """Summarize timing records, retaining incomplete evidence after a kill."""
    phases: dict[str, list[float]] = {}
    per_node: dict[str, float] = {}
    failure_reports: list[dict[str, object]] = []
    failure_report_count = 0
    failure_summary_truncated = False
    finished = False
    exitstatus: int | None = None
    selected_items: int | None = None
    truncated = False
    if path.is_file():
        for line in path.read_text(encoding="utf-8").splitlines():
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue
            phase = row.get("phase")
            seconds = row.get("seconds")
            if row.get("outcome") == "failed":
                failure_report_count += 1
                failure_longrepr = row.get("failure_longrepr")
                excerpt_truncated = row.get("failure_longrepr_truncated") is True
                if isinstance(failure_longrepr, str):
                    encoded_excerpt = failure_longrepr.encode("utf-8")
                    if len(encoded_excerpt) > 2048:
                        failure_longrepr = encoded_excerpt[:2048].decode(
                            "utf-8", errors="ignore"
                        )
                        excerpt_truncated = True
                else:
                    failure_longrepr = None
                if len(failure_reports) < 20:
                    failure_reports.append(
                        {
                            "nodeid": row.get("nodeid"),
                            "phase": phase,
                            "outcome": "failed",
                            "failure_longrepr_excerpt": failure_longrepr,
                            "failure_longrepr_truncated": excerpt_truncated,
                        }
                    )
                else:
                    failure_summary_truncated = True
                failure_summary_truncated |= excerpt_truncated
            if isinstance(phase, str) and type(seconds) in (int, float):
                phases.setdefault(phase, []).append(float(seconds))
                if phase == "collection":
                    count = row.get("selected_items")
                    selected_items = count if type(count) is int else None
                nodeid = row.get("nodeid")
                if isinstance(nodeid, str):
                    per_node[nodeid] = per_node.get(nodeid, 0.0) + float(seconds)
            if row.get("status") == "finished":
                finished = True
                status = row.get("exitstatus")
                exitstatus = status if type(status) is int else None
            if row.get("status") == "truncated":
                truncated = True
    summary = {
        name: {
            "count": len(values),
            "total_seconds": sum(values),
            "max_seconds": max(values, default=0.0),
        }
        for name, values in phases.items()
    }
    test_phases = {
        name: data
        for name, data in summary.items()
        if name in {"setup", "call", "teardown"}
    }
    return {
        "phases": summary,
        "test_phase_totals": test_phases,
        "slowest_test_nodes": [
            {"nodeid": nodeid, "seconds": seconds}
            for nodeid, seconds in sorted(
                per_node.items(), key=lambda item: (-item[1], item[0])
            )[:20]
        ],
        "failure_report_count": failure_report_count,
        "failure_reports": failure_reports,
        "failure_reports_truncated": failure_summary_truncated,
        "truncated": truncated,
        "complete": finished and not truncated and "collection" in phases,
        "selected_items": selected_items,
        "pytest_exitstatus": exitstatus,
    }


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
    record_fields: Mapping[str, object] | None = None,
    progress_watchdog: IsabelleSessionWatchdog | None = None,
    proof_generation: str | None = None,
    output_limit_bytes: int = 8 * 1024**2,
) -> bool:
    before = git_source(run.root).as_dict()
    generation = proof_generation if proof_generation is not None else uuid4().hex
    environment = pytest_environment()
    policy_handoff.configure(run, name, pytest_run, before, generation, environment)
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
    if pytest_run:
        environment[PYTEST_RUNNER_ENV] = generation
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
        active_test_timeout=PYTHON_TEST_SECONDS if pytest_run else None,
        progress_watchdog=progress_watchdog,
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


def quality(run: EvidenceRun, *, acceptance: bool = False) -> bool:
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


def pytest_selection(
    suite: str, selectors: tuple[str, ...], *, unit_only: bool = False
) -> tuple[tuple[str, ...], str]:
    if unit_only and suite != "unit":
        raise ValueError("--unit-only requires --suite unit")
    if selectors:
        if suite == "all":
            raise ValueError("--select cannot narrow the full --suite all run")
        if suite == "p0":
            allowed = set(P0)
            if any(selector.split("::", 1)[0] not in allowed for selector in selectors):
                raise ValueError(
                    "P0 selections must remain within the canonical P0 files"
                )
        return minimal_selectors(selectors), "not validation" if unit_only else ""
    if suite == "p0":
        return P0, ""
    return ("tests",), "not validation" if suite == "unit" else ""


def pytest_command(
    output_directory: Path,
    suite: str,
    selectors: tuple[str, ...],
    mark: str,
    *,
    profile: bool = False,
) -> tuple[str, ...]:
    xml = output_directory / f"{suite}.xml"
    timing = output_directory / f"{suite}.phases.jsonl"
    command = [
        sys.executable,
        "-m",
        "pytest",
        "-p",
        "pytest_timeout",
        "-p",
        "devtools.checks.pytest_policy",
        "-p",
        "devtools.benchmarks.pytest_timing",
        "--timeout",
        str(PYTHON_TEST_SECONDS),
        "--timeout-method",
        "thread",
        "--timeout-disable-debugger-detection",
        "--timing-output",
        str(timing),
        "-q",
        "--tb=short",
        "--strict-markers",
        "-o",
        "addopts=",
    ]
    if mark:
        command.extend(("-m", mark))
    if profile:
        command.extend(("--profile-output", str(output_directory / f"{suite}.pstats")))
    if suite == "unit" and selectors == ("tests",) and mark == "not validation":
        # Keep the same selected manifest as ``-m 'not validation'`` while
        # avoiding imports/collection of the explicit validation tree.
        command.extend(("--ignore", "tests/validation"))
    command.extend((*selectors, f"--junitxml={xml}"))
    return tuple(command)


def pytest_suite(
    run: EvidenceRun,
    suite: str,
    selectors: tuple[str, ...] = (),
    *,
    acceptance: bool = False,
    profile: bool = False,
    unit_only: bool = False,
) -> bool:
    try:
        selected, mark = pytest_selection(suite, selectors, unit_only=unit_only)
    except ValueError as error:
        run.record(
            {"name": f"{suite}-selection", "outcome": "rejected", "detail": str(error)}
        )
        return False
    policy = PYTHON_TEST if len(selected) == 1 and "::" in selected[0] else PYTHON_SUITE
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
        if suite == "all":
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
        return False
    return True


def proofs(
    run: EvidenceRun,
    executable: str,
    sessions: tuple[str, ...],
    *,
    acceptance: bool = False,
) -> bool:
    from devtools.checks.isabelle_registry import discover_sessions
    from devtools.checks.isabelle_syntax import session_dependency_closure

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
    requested = tuple(dict.fromkeys(sessions))
    closure = (
        session_dependency_closure(declared, requested)
        if requested
        else tuple(session.name for session in declared)
    )
    local_names = {session.name for session in declared}
    selection = (
        ("-d", str(theory_root), *requested) if requested else ("-D", str(theory_root))
    )
    tool_environment = (
        "env",
        f"ISABELLE_TOOL_JAVA_OPTIONS={ISABELLE_JAVA_OPTIONS}",
        f"ML_OPTIONS={ISABELLE_ML_OPTIONS}",
    )
    inventory_command = _isabelle_environment_command(
        executable,
        tool_environment[1:],
        ("sessions", "-b", *selection),
    )
    if not execute(
        run,
        "proof-session-inventory",
        inventory_command,
        ExecutionPolicy(ISABELLE_SESSION_SECONDS, ISABELLE_MEMORY_BYTES),
        acceptance=acceptance,
        record_fields={"inventory_request": list(selection)},
    ):
        return False
    inventory_log = run.path / "proof-session-inventory.log"
    try:
        inventory_roots = requested or tuple(session.name for session in declared)
        inventory = parse_session_inventory(
            inventory_log.read_text(encoding="utf-8"), inventory_roots
        )
    except (OSError, ValueError) as error:
        run.record(
            {
                "name": "proof-session-inventory-parse",
                "outcome": "rejected",
                "detail": str(error),
            }
        )
        return False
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
                frozenset(inventory_roots),
                frozenset(inventory),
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
        inventory, ISABELLE_SESSION_SECONDS, proof_progress=progress
    )
    completed = execute(
        run,
        "proofs",
        command,
        isabelle_policy(len(inventory)),
        acceptance=acceptance,
        record_fields={
            "session_inventory_count": len(inventory),
            "session_inventory": list(inventory),
            "project_dependency_session_count": len(closure),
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
            build_log.read_text(encoding="utf-8"), inventory, succeeded=completed
        )
        summary["local_dependency_session_count"] = len(closure)
        summary["external_session_dependencies"] = [
            name for name in inventory if name not in local_names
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
    """Compare guarded source-cycle native bytes with the admitted package asset."""
    from devtools.checks.installed_distribution import (
        SOURCE_CYCLE_NATIVE_EXPORT,
        SOURCE_CYCLE_RELEASE_ASSET,
        verify_source_cycle_native_export,
    )
    from number_compiler.sequences.comma.source_cycle_store import (
        SOURCE_CYCLE_SESSION,
        SOURCE_CYCLE_THEOREM,
    )

    session, theorem = SOURCE_CYCLE_SESSION, SOURCE_CYCLE_THEOREM
    export_name, asset_name = SOURCE_CYCLE_NATIVE_EXPORT, SOURCE_CYCLE_RELEASE_ASSET
    verifier = verify_source_cycle_native_export

    export_root = run.path / "comma-native-export"
    export_root.mkdir()
    release_theory = theorem.rpartition(".")[0]
    if not execute(
        run,
        "comma-native-export",
        _isabelle_environment_command(
            executable,
            (f"ISABELLE_TOOL_JAVA_OPTIONS={ISABELLE_JAVA_OPTIONS}",),
            (
                "export",
                "-n",
                "-d",
                str(isabelle_root(run.root)),
                "-O",
                str(export_root),
                "-x",
                f"{session}.{release_theory}:{export_name}",
                session,
            ),
        ),
        PYTHON_COMMAND,
        acceptance=True,
    ):
        return False
    try:
        digest = verifier(
            export_root,
            run.root / "src" / "number_compiler" / "kernels" / asset_name,
        )
    except (OSError, ValueError, PermissionError) as error:
        run.record(
            {
                "name": "comma-native-package-identity",
                "outcome": "rejected",
                "detail": str(error),
            }
        )
        return False
    run.record(
        {
            "name": "comma-native-package-identity",
            "outcome": "verified",
            "artifact_sha256": digest,
        }
    )
    return True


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
            passed = quality(run, acceptance=acceptance) and passed
        if options.suite in ("unit", "p0", "all"):
            passed = (
                pytest_suite(
                    run,
                    options.suite,
                    tuple(options.select),
                    acceptance=acceptance,
                    profile=getattr(options, "profile", False),
                    unit_only=getattr(options, "unit_only", False),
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
    mode.add_argument("--suite", choices=("quality", "unit", "proofs", "p0", "all"))
    mode.add_argument(
        "--comma-stage", choices=("source", "kernel", "export", "installed", "release")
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
    if options.suite in ("unit", "p0", "all"):
        forbidden = forbidden_environment_overrides(os.environ)
        if forbidden:
            parser.error(
                "pytest environment overrides are disabled: " + ", ".join(forbidden)
            )
    if options.session and options.suite not in ("proofs", "all"):
        parser.error("--session is only valid with --suite proofs or all")
    if options.select and options.suite in ("proofs", "quality", "all"):
        parser.error("--select applies only to unit or P0 pytest suites")
    if options.session and options.suite == "all":
        parser.error("--session cannot narrow the aggregate --suite all proof build")
    previous = signal.signal(signal.SIGTERM, interrupted)
    repository = repository_root().resolve()
    acceptance_run: EvidenceRun | None = None
    try:
        if options.acceptance or options.comma_stage in ("kernel", "export", "release"):
            with acceptance_checkout(repository) as checkout:
                status, acceptance_run = _run(checkout, repository, options, True)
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
