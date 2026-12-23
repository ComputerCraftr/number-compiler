"""Guard the registered Isabelle sessions and record their individual budgets."""

import os
from collections.abc import Callable
from pathlib import Path
from uuid import uuid4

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
from devtools.checks.validation_policy import ISABELLE_SESSION_SECONDS, isabelle_policy
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
)


def check_proofs(
    run: EvidenceRun,
    executable: str,
    sessions: tuple[str, ...],
    *,
    acceptance: bool,
    execute: Callable[..., bool],
    theory_root: Path,
) -> bool:
    from devtools.checks.isabelle_preflight import observe_isabelle_version
    from devtools.checks.isabelle_registry import select_proof_sessions

    if not observe_isabelle_version(run, executable, execute, acceptance=acceptance):
        return False

    try:
        declared, requested, selection = select_proof_sessions(theory_root, sessions)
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
