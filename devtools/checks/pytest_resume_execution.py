"""Individually guarded, durable pytest turns for offline experiments.

These attempts are not release receipts: collection and shard origins, wheel
binding, and the aggregate gate must be verified separately before reuse.
"""

from __future__ import annotations

import json
import os
from collections.abc import Callable, Mapping
from dataclasses import asdict, dataclass
from hashlib import sha256
from pathlib import Path
from types import MappingProxyType
from uuid import uuid4

from devtools.checks.guard_output import GuardResult
from devtools.checks.process_guard import GuardLockBusy, run_guarded
from devtools.checks.pytest_commands import VALIDATION_MARK, pytest_command
from devtools.checks.pytest_partition import (
    COLLECTION_OPTION,
    SHARD_MODE_ENV,
    SHARD_OPTION,
)
from devtools.checks.pytest_plan import PARTITION_PLUGIN, Shard
from devtools.checks.pytest_policy import ACTIVE_TEST_ENV, FORBIDDEN_OVERRIDE_ENV
from devtools.checks.test_run_evidence import PROVENANCE_MODE_ENV, pytest_environment
from devtools.checks.validation_policy import (
    POLICY_VERSION,
    PYTEST_RUNNER_ENV,
    PYTHON_MEMORY_BYTES,
    PYTHON_TEST_SECONDS,
    evidence_limits,
)
from devtools.git_source import PreserveAcceptanceCheckoutError, git_source

_TURN_SECONDS = 120


@dataclass(frozen=True)
class TurnResult:
    guard: GuardResult
    record: Mapping[str, object]
    environment: Mapping[str, str]


Prelaunch = Callable[[Path, tuple[str, ...], Mapping[str, str]], None]


def persist_turn_json(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    descriptor = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def python_installation_root(prefix: Path) -> Path:
    """Include a versioned Homebrew installation's linked site-packages."""
    base = prefix.resolve(strict=True)
    if (
        base.parent.name == "Versions"
        and base.parent.parent.name == "Python.framework"
        and base.parent.parent.parent.name == "Frameworks"
        and base.parents[3].parent.name.startswith("python@")
        and base.parents[3].parent.parent.name == "Cellar"
    ):
        return base.parents[3]
    return base


def turn_environment(root: Path, supplied: Mapping[str, str]) -> dict[str, str]:
    env = pytest_environment()
    env.update(supplied)
    # The caller cannot weaken the collection, plugin, or provenance policy.
    for key in FORBIDDEN_OVERRIDE_ENV:
        env.pop(key, None)
    env.update(
        {
            "PYTEST_DISABLE_PLUGIN_AUTOLOAD": "1",
            "PYTHONPATH": str((root / "src").resolve()),
            "PYTHONDONTWRITEBYTECODE": "1",
            "NUMBER_COMPILER_ACCEPTANCE_ROOT": str(root.resolve()),
            PROVENANCE_MODE_ENV: "acceptance",
            PYTEST_RUNNER_ENV: uuid4().hex,
        }
    )
    return env


def _guarded_turn(
    root: Path,
    attempt: Path,
    command: tuple[str, ...],
    env: Mapping[str, str],
    *,
    active_test: Path | None,
    prelaunch: Prelaunch | None,
) -> TurnResult:
    source = git_source(root)
    if source.dirty:
        raise ValueError("offline pytest turn requires a clean checkout")
    environment = dict(env)
    environment_digest = sha256(
        json.dumps(environment, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    if prelaunch is not None:
        prelaunch(attempt, command, MappingProxyType(environment))
        if git_source(root) != source:
            raise PreserveAcceptanceCheckoutError("pytest source changed before launch")
    try:
        try:
            result = run_guarded(
                command,
                output=attempt / "all.log",
                cwd=root,
                timeout=_TURN_SECONDS,
                memory_bytes=PYTHON_MEMORY_BYTES,
                environment=environment,
                active_test_path=active_test,
                active_test_timeout=PYTHON_TEST_SECONDS if active_test else None,
            )
            started = True
        except GuardLockBusy as error:
            result = error.result(PYTHON_MEMORY_BYTES)
            started = False
    except BaseException as error:
        # Do not resume or seal an attempt whose process retirement is unknown.
        persist_turn_json(
            attempt / "guard.json",
            {
                "outcome": "interrupted",
                "cleanup_confirmed": False,
                "detail": str(error),
            },
        )
        raise PreserveAcceptanceCheckoutError(
            "pytest turn retirement is unconfirmed; preserve checkout and attempt"
        ) from error
    try:
        after = git_source(root)
    except (OSError, RuntimeError, ValueError) as error:
        persist_turn_json(
            attempt / "guard.json",
            {
                "result": asdict(result),
                "child_started": started,
                "source_before": source.as_dict(),
                "source_after": None,
                "detail": f"could not verify source after retirement: {error}",
            },
        )
        raise PreserveAcceptanceCheckoutError(
            "pytest turn source could not be checked after retirement"
        ) from error
    record: dict[str, object] = {
        **asdict(result),
        "result": asdict(result),
        "process_outcome": result.outcome,
        "child_started": started,
        "command": list(command),
        "policy_version": POLICY_VERSION,
        "timeout_seconds": _TURN_SECONDS,
        "memory_bytes": PYTHON_MEMORY_BYTES,
        "git_source_before": source.as_dict(),
        "git_source_after": after.as_dict(),
        "source_before": source.as_dict(),
        "source_after": after.as_dict(),
        "environment_sha256": environment_digest,
        "policy": evidence_limits(),
    }
    persist_turn_json(attempt / "guard.json", record)
    if result.cleanup_confirmed is not True:
        raise PreserveAcceptanceCheckoutError(
            "pytest turn descendants are not confirmed retired"
        )
    if source != after or after.dirty:
        raise PreserveAcceptanceCheckoutError("pytest turn source changed")
    return TurnResult(result, MappingProxyType(record), MappingProxyType(environment))


def run_collection_turn(
    root: Path,
    attempt: Path,
    *,
    environment: Mapping[str, str],
    prelaunch: Prelaunch | None = None,
) -> TurnResult:
    """Collect the complete fixed release selection under one watchdog."""
    root = root.resolve(strict=True)
    attempt = attempt.resolve()
    if attempt.is_relative_to(root):
        raise ValueError("pytest attempt must be outside the checkout")
    attempt.mkdir(parents=True, exist_ok=False)
    command = (
        *pytest_command(attempt, "all", ("tests",), VALIDATION_MARK),
        "-p",
        PARTITION_PLUGIN,
        "-o",
        f"cache_dir={attempt / 'pytest-cache'}",
        "--collect-only",
        COLLECTION_OPTION,
        str(attempt / "nodes.json"),
    )
    return _guarded_turn(
        root,
        attempt,
        command,
        turn_environment(root, environment),
        active_test=None,
        prelaunch=prelaunch,
    )


def run_shard_turn(
    root: Path,
    attempt: Path,
    shard: Shard,
    *,
    environment: Mapping[str, str],
    prelaunch: Prelaunch | None = None,
) -> TurnResult:
    """Run one fixed selection and persist its exact guarded process outcome."""
    if not shard.nodes:
        raise ValueError("pytest turn cannot run an empty shard")
    root = root.resolve(strict=True)
    attempt = attempt.resolve()
    if attempt.is_relative_to(root):
        raise ValueError("pytest attempt must be outside the checkout")
    attempt.mkdir(parents=True, exist_ok=False)
    persist_turn_json(attempt / "selection.json", shard.nodes)
    files = tuple(dict.fromkeys(node.partition("::")[0] for node, _ in shard.nodes))
    env = turn_environment(root, environment)
    active_test = attempt / "active-test"
    env.update({ACTIVE_TEST_ENV: str(active_test), SHARD_MODE_ENV: shard.mode})
    command = (
        *pytest_command(attempt, "all", files, VALIDATION_MARK),
        "-p",
        PARTITION_PLUGIN,
        "-o",
        f"cache_dir={attempt / 'pytest-cache'}",
        SHARD_OPTION,
        str(attempt / "selection.json"),
    )
    return _guarded_turn(
        root, attempt, command, env, active_test=active_test, prelaunch=prelaunch
    )
