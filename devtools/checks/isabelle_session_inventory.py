"""Check Isabelle's native theory imports and parent-heap inventories."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from devtools.checks.isabelle_session_watchdog import parse_session_inventory
from devtools.checks.isabelle_syntax import (
    session_dependency_closure,
    session_parent_closure,
)
from devtools.checks.validation_policy import (
    ISABELLE_JAVA_OPTIONS,
    ISABELLE_MEMORY_BYTES,
    ISABELLE_ML_OPTIONS,
    ISABELLE_SESSION_SECONDS,
    ExecutionPolicy,
)

if TYPE_CHECKING:
    from devtools.checks.isabelle_syntax import Session
    from devtools.checks.pyright_runner import ExecuteCommand
    from devtools.runs import EvidenceRun


ISABELLE_TOOL_ENVIRONMENT = (
    f"ISABELLE_TOOL_JAVA_OPTIONS={ISABELLE_JAVA_OPTIONS}",
    f"ML_OPTIONS={ISABELLE_ML_OPTIONS}",
)


def isabelle_environment_command(
    executable: str, assignments: tuple[str, ...], arguments: tuple[str, ...]
) -> tuple[str, ...]:
    """Run an Isabelle tool after setting its environment in Isabelle's env."""
    return (executable, "env", *assignments, executable, *arguments)


@dataclass(frozen=True, slots=True)
class ProofSessionInventories:
    imported: tuple[str, ...]
    built: tuple[str, ...]
    project_import_count: int
    project_build_count: int


def check_proof_session_inventories(
    run: EvidenceRun,
    executable: str,
    selection: tuple[str, ...],
    declared: tuple[Session, ...],
    requested: tuple[str, ...],
    *,
    execute: ExecuteCommand,
    acceptance: bool,
) -> ProofSessionInventories | None:
    """Validate both native graphs before starting the checked build."""
    import_closure = session_dependency_closure(declared, requested)
    build_closure = session_parent_closure(declared, requested)
    if acceptance:
        from devtools.checks.isabelle_cache import active_isabelle_cache

        if active_isabelle_cache() is not None:
            from devtools.checks.isabelle_head_inputs import (
                stage,
                stage_representatives,
            )

            stages = (
                ("Comma_CRT_Real_Heads_Source", stage),
                ("Comma_CRT_Rep35_Publisher", stage_representatives),
            )
            for dependency, issue in stages:
                if dependency not in import_closure:
                    continue
                try:
                    if not issue(run, acceptance=acceptance, execute=execute):
                        return None
                except (OSError, ValueError) as error:
                    run.record(
                        {
                            "name": "crt-inputs",
                            "outcome": "rejected",
                            "detail": str(error),
                        }
                    )
                    return None
    local_names = {session.name for session in declared}

    def check(
        name: str,
        label: str,
        scope: str,
        flags: tuple[str, ...],
        required: tuple[str, ...],
    ) -> tuple[str, ...] | None:
        command = isabelle_environment_command(
            executable, ISABELLE_TOOL_ENVIRONMENT, ("sessions", *flags, *selection)
        )
        if not execute(
            run,
            name,
            command,
            ExecutionPolicy(ISABELLE_SESSION_SECONDS, ISABELLE_MEMORY_BYTES),
            acceptance=acceptance,
            record_fields={
                "inventory_request": list(selection),
                "inventory_scope": scope,
            },
        ):
            return None
        try:
            inventory = parse_session_inventory(
                (run.path / f"{name}.log").read_text(encoding="utf-8"), required
            )
            unexpected = sorted((set(inventory) & local_names) - set(required))
            if unexpected:
                raise ValueError(
                    "native Isabelle inventory included unselected project sessions: "
                    + ", ".join(unexpected)
                )
        except (OSError, ValueError) as error:
            run.record({"name": label, "outcome": "rejected", "detail": str(error)})
            return None
        run.record(
            {
                "name": label,
                "outcome": "accepted",
                "inventory_scope": scope,
                "native_inventory": list(inventory),
                "required_project_sessions": list(required),
            }
        )
        return inventory

    imported = check(
        "proof-session-inventory",
        "proof-session-import-inventory-parse",
        "imports_graph",
        (),
        import_closure,
    )
    if imported is None:
        return None
    built = check(
        "proof-session-build-inventory",
        "proof-session-build-inventory-parse",
        "build_graph",
        ("-b",),
        build_closure,
    )
    if built is None:
        return None
    return ProofSessionInventories(
        imported, built, len(import_closure), len(build_closure)
    )
