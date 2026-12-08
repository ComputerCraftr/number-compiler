"""Inspect Isabelle heap freshness without issuing proof or export authority."""

from __future__ import annotations

import json
import re
from collections.abc import Mapping
from typing import TYPE_CHECKING, Protocol

from devtools.checks.isabelle_registry import select_proof_sessions
from devtools.checks.isabelle_session_inventory import (
    ISABELLE_TOOL_ENVIRONMENT,
    check_proof_session_inventories,
    isabelle_environment_command,
)
from devtools.checks.isabelle_session_watchdog import IsabelleSessionWatchdog
from devtools.checks.validation_policy import (
    ISABELLE_JOBS,
    ISABELLE_MEMORY_BYTES,
    ISABELLE_OPTIONS,
    ISABELLE_SESSION_SECONDS,
    PYTHON_COMMAND,
    ExecutionPolicy,
)
from devtools.paths import isabelle_root
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping

if TYPE_CHECKING:
    from devtools.runs import EvidenceRun


class ProofExecute(Protocol):
    def __call__(
        self,
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy = PYTHON_COMMAND,
        *,
        acceptance: bool = False,
        record_fields: Mapping[str, object] | None = None,
        progress_watchdog: IsabelleSessionWatchdog | None = None,
        output_limit_bytes: int = 8 * 1024**2,
    ) -> bool: ...


def observe_isabelle_version(
    run: EvidenceRun, executable: str, execute: ProofExecute, *, acceptance: bool
) -> bool:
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
        version = (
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
    if not version:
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
            "tool_versions": {"isabelle": version},
        }
    )
    return True


def proof_build_command(
    executable: str,
    selection: tuple[str, ...],
    environment: tuple[str, ...] = ISABELLE_TOOL_ENVIRONMENT,
    *,
    no_build: bool = False,
) -> tuple[str, ...]:
    """Use the same options and selection for proof builds and freshness checks."""
    build = ["build", "-v", "-b"]
    if no_build:
        build.append("-n")
    build.extend(("-j", str(ISABELLE_JOBS)))
    for option in ISABELLE_OPTIONS:
        build.extend(("-o", option))
    build.extend(selection)
    return isabelle_environment_command(executable, environment, tuple(build))


_SKIPPED = re.compile(r"^\s*Skipping ([A-Za-z0-9_][A-Za-z0-9_.+-]*) \.\.\.\s*$")
_SESSION = re.compile(r"^\s*Session [^\s/]+/([A-Za-z0-9_][A-Za-z0-9_.+-]*)(?:\s|$)")
_UNFINISHED = re.compile(r"^\s*Unfinished session\(s\):\s*(.+)$")


def freshness_status(
    text: str, inventory: tuple[str, ...], process: Mapping[str, object]
) -> tuple[str, tuple[str, ...]]:
    """Report only complete native outcomes, grouping stale and missing outputs."""
    allowed = set(inventory)
    observed: set[str] = set()
    skipped: set[str] = set()
    unfinished: set[str] = set()
    for line in text.splitlines():
        if match := _SESSION.match(line):
            observed.add(match.group(1))
        elif match := _SKIPPED.fullmatch(line):
            if match.group(1) in skipped:
                raise ValueError("duplicate skipped session")
            skipped.add(match.group(1))
        elif match := _UNFINISHED.fullmatch(line):
            unfinished.update(part.strip() for part in match.group(1).split(","))
        elif line.lstrip().startswith(
            ("***", "Building ", "Running ", "Skipping ", "Unfinished session")
        ):
            raise ValueError("freshness check emitted an error or executed a session")
    if (
        not allowed
        or not allowed <= observed
        or skipped - allowed
        or unfinished - allowed
        or unfinished != skipped
        or process.get("cleanup_confirmed") is not True
        or process.get("git_state_stable_for_mode") is not True
    ):
        raise ValueError("freshness check has incomplete or foreign session evidence")
    outcome, code = process.get("process_outcome"), process.get("child_returncode")
    if outcome == "completed" and type(code) is int and code == 0 and not skipped:
        return "up_to_date", ()
    if outcome == "child_failed" and type(code) is int and code == 1 and skipped:
        return "needs_build", tuple(sorted(skipped))
    raise ValueError("freshness check did not produce a complete native result")


def proof_cache_preflight(
    run: EvidenceRun, executable: str, sessions: tuple[str, ...], execute: ProofExecute
) -> bool:
    """Check freshness under the active cache lease, never issuing proof evidence."""
    from devtools.checks.isabelle_cache import active_isabelle_cache

    if active_isabelle_cache() is None:
        run.record(
            {
                "name": "proof-cache-preflight",
                "outcome": "rejected",
                "detail": "missing cache lease",
            }
        )
        return False
    if not observe_isabelle_version(run, executable, execute, acceptance=True):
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
        acceptance=True,
    )
    if inventories is None:
        return False
    command = proof_build_command(executable, selection, no_build=True)
    execute(
        run,
        "proof-cache-preflight",
        command,
        ExecutionPolicy(ISABELLE_SESSION_SECONDS, ISABELLE_MEMORY_BYTES),
        acceptance=True,
        record_fields={
            "selected_root_sessions": list(requested),
            "session_build_inventory": list(inventories.built),
            "authority": "diagnostic_only",
        },
        progress_watchdog=IsabelleSessionWatchdog(
            inventories.built, ISABELLE_SESSION_SECONDS
        ),
    )
    try:
        text = (run.path / "proof-cache-preflight.log").read_text(encoding="utf-8")
        raw: object = json.loads(
            (run.path / "proof-cache-preflight.json").read_text(encoding="utf-8")
        )
        process = string_keyed_mapping(raw)
        if process is None:
            raise ValueError("freshness check has a malformed process receipt")
        status, skipped = freshness_status(text, inventories.built, process)
    except (OSError, ValueError) as error:
        print(f"proof-cache-freshness: unavailable ({error})")
        run.record(
            {
                "name": "proof-cache-freshness",
                "outcome": "unavailable",
                "detail": str(error),
            }
        )
        return False
    print(f"proof-cache-freshness: {status}")
    run.record(
        {
            "name": "proof-cache-freshness",
            "outcome": status,
            "needs_build": list(skipped),
            "selected_root_sessions": list(requested),
            "authority": "diagnostic_only",
        }
    )
    return status == "up_to_date"
