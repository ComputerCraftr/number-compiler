"""Share a guarded proof-index projection with its all-suite pytest consumer."""

from __future__ import annotations

import hashlib
import json
import os
import sys
from collections.abc import Mapping
from pathlib import Path
from typing import TYPE_CHECKING, TypeAlias

from devtools.checks.policy_report_handoff import (
    load_run_bound_token,
    read_evidence_bytes,
    unique_json_object,
)
from devtools.checks.validation_policy import PYTEST_RUNNER_ENV
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

if TYPE_CHECKING:
    from devtools.runs import EvidenceRun

ProofIndexSummary: TypeAlias = tuple[int, str, tuple[str, ...]]

PROOF_INDEX_REPORT_ENV = "NUMBER_COMPILER_PROOF_INDEX_HANDOFF"
PROOF_INDEX_SUMMARY_NAME = "proof-index-summary.json"
_DIGEST_FIELD = "proof_index_summary_sha256"
_MAX_BYTES = 1024**2
_TOKEN_FIELDS = {
    "version",
    "run_path",
    "run_id",
    "source_root",
    "source",
    "pytest_generation",
    "proof_generation",
    "sha256",
    "request_sha256",
    "outcomes_sha256",
}


def proof_index_command(
    summary_path: Path, *, require_comma_release_owner: bool
) -> tuple[str, ...]:
    """Return the exact release command whose result may be handed to pytest."""
    command = (
        sys.executable,
        "-m",
        "devtools.checks.isabelle_proof_index",
        "--release-summary-json",
        str(summary_path),
    )
    return (
        (*command, "--require-comma-release-owner")
        if require_comma_release_owner
        else command
    )


def _read(path: Path) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise ValueError("proof-index evidence is not a regular file")
    return read_evidence_bytes(path, maximum_bytes=_MAX_BYTES)


def _read_run_file(path: Path) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise ValueError("proof-index run evidence is not a regular file")
    return read_evidence_bytes(path)


def _parse_summary(raw: bytes) -> ProofIndexSummary | None:
    summary = string_keyed_mapping(
        json.loads(raw, object_pairs_hook=unique_json_object)
    )
    if summary is None or set(summary) != {"schema_version", "comma_release_owner"}:
        return None
    schema = summary.get("schema_version")
    owner = string_keyed_mapping(summary.get("comma_release_owner"))
    if (
        type(schema) is not int
        or owner is None
        or set(owner) != {"status", "violations"}
    ):
        return None
    status = owner.get("status")
    violations = owner.get("violations")
    if type(status) is not str or not is_object_list(violations):
        return None
    findings: list[str] = []
    for item in violations:
        if type(item) is not str:
            return None
        findings.append(item)
    if schema != 2 or status != "PASS" or violations:
        return None
    return schema, status, tuple(findings)


def _successful_step(
    record: Mapping[str, object],
    source: Mapping[str, object],
    root: Path,
    run_path: Path,
) -> bool:
    mode = record.get("evidence_mode")
    checks = record.get("checks")
    if type(mode) is not str or mode not in {"acceptance", "development"}:
        return False
    if source.get("git_dirty") is not False or not is_object_list(checks):
        return False
    if "proof-index" not in checks:
        return False
    return (
        record.get("name") == "quality-independent"
        and record.get("outcome") == record.get("process_outcome") == "completed"
        and type(record.get("child_returncode")) is int
        and record.get("child_returncode") == 0
        and record.get("cleanup_confirmed") is True
        and record.get("cwd") == str(root)
        and record.get("command")
        == [
            sys.executable,
            "-m",
            "devtools.checks.release",
            "--worker-plan",
            str(run_path / "quality-request.json"),
        ]
        and record.get("execution_mode") == "parallel-quality"
        and record.get("git_source_before") == record.get("git_source_after") == source
        and record.get("git_state_stable_for_mode") is True
    )


def _quality_inputs(
    run_path: Path, *, require_comma_release_owner: bool
) -> tuple[bytes, bytes] | None:
    """Require one exact proof-index command and its successful child outcome."""
    request_bytes = _read_run_file(run_path / "quality-request.json")
    outcomes_bytes = _read_run_file(run_path / "quality-workers" / "outcomes.json")
    request = string_keyed_mapping(
        json.loads(request_bytes, object_pairs_hook=unique_json_object)
    )
    if request is None:
        return None
    commands = request.get("commands")
    if not is_object_list(commands):
        return None
    command_names: list[str] = []
    proof_commands: list[list[object]] = []
    for item in commands:
        if not is_object_list(item) or len(item) != 2:
            return None
        name, command = item
        if type(name) is not str or not is_object_list(command):
            return None
        if any(type(argument) is not str for argument in command):
            return None
        command_names.append(name)
        if name == "proof-index":
            proof_commands.append(command)
    expected = list(
        proof_index_command(
            run_path / PROOF_INDEX_SUMMARY_NAME,
            require_comma_release_owner=require_comma_release_owner,
        )
    )
    if len(command_names) != len(set(command_names)) or proof_commands != [expected]:
        return None
    outcomes = json.loads(outcomes_bytes, object_pairs_hook=unique_json_object)
    if not is_object_list(outcomes):
        return None
    outcome_rows = tuple(string_keyed_mapping(item) for item in outcomes)
    if len(outcome_rows) != len(command_names) or any(
        row is None for row in outcome_rows
    ):
        return None
    rows = tuple(row for row in outcome_rows if row is not None)
    row_names = tuple(row.get("name") for row in rows)
    if any(type(name) is not str for name in row_names):
        return None
    if set(row_names) != set(command_names):
        return None
    proof_rows = tuple(row for row in rows if row.get("name") == "proof-index")
    if (
        len(proof_rows) != 1
        or type(proof_rows[0].get("returncode")) is not int
        or proof_rows[0].get("returncode") != 0
    ):
        return None
    return request_bytes, outcomes_bytes


def bind_report(run: EvidenceRun, name: str, record: dict[str, object]) -> None:
    """Seal the compact report after the guarded quality worker completes."""
    if name != "quality-independent":
        return
    # The release executor supplies this cwd to run_guarded for the command.
    record["cwd"] = str(run.root)
    source = string_keyed_mapping(record.get("git_source_before"))
    if source is None or not _successful_step(record, source, run.root, run.path):
        return
    try:
        inputs = _quality_inputs(
            run.path,
            require_comma_release_owner=record.get("evidence_mode") == "acceptance",
        )
        summary_bytes = _read(run.path / PROOF_INDEX_SUMMARY_NAME)
        if inputs is None or _parse_summary(summary_bytes) is None:
            return
    except (OSError, ValueError, json.JSONDecodeError):
        return
    request_bytes, outcomes_bytes = inputs
    record[_DIGEST_FIELD] = hashlib.sha256(summary_bytes).hexdigest()
    record["proof_index_request_sha256"] = hashlib.sha256(request_bytes).hexdigest()
    record["proof_index_outcomes_sha256"] = hashlib.sha256(outcomes_bytes).hexdigest()


def configure(
    run: EvidenceRun,
    name: str,
    pytest_context: bool,
    source: Mapping[str, object],
    generation: str,
    environment: dict[str, str],
) -> None:
    """Pass only this clean run's successful proof-index result to full pytest."""
    environment.pop(PROOF_INDEX_REPORT_ENV, None)
    if (
        name not in ("all", "source-unit")
        or not pytest_context
        or source.get("git_dirty") is not False
    ):
        return
    if source != run.manifest.get("git_source_before"):
        return
    steps = run.manifest.get("steps")
    if not is_object_list(steps):
        return
    records = tuple(string_keyed_mapping(step) for step in steps)
    proof_steps = tuple(
        record
        for record in records
        if record is not None and record.get("name") == "quality-independent"
    )
    if len(proof_steps) != 1:
        return
    record = proof_steps[0]
    digest = record.get(_DIGEST_FIELD)
    proof_generation = record.get("proof_generation")
    request_digest = record.get("proof_index_request_sha256")
    outcomes_digest = record.get("proof_index_outcomes_sha256")
    if not all(
        isinstance(item, str)
        for item in (digest, proof_generation, request_digest, outcomes_digest)
    ):
        return
    if not _successful_step(record, source, run.root, run.path):
        return
    try:
        inputs = _quality_inputs(
            run.path,
            require_comma_release_owner=record.get("evidence_mode") == "acceptance",
        )
        summary_bytes = _read(run.path / PROOF_INDEX_SUMMARY_NAME)
        if (
            inputs is None
            or hashlib.sha256(summary_bytes).hexdigest() != digest
            or hashlib.sha256(inputs[0]).hexdigest() != request_digest
            or hashlib.sha256(inputs[1]).hexdigest() != outcomes_digest
            or _parse_summary(summary_bytes) is None
            or not _manifest_has_successful_quality(
                run.path,
                run.root,
                source,
                record,
                request_digest,
                outcomes_digest,
            )
        ):
            return
    except (OSError, ValueError, json.JSONDecodeError):
        return
    environment[PROOF_INDEX_REPORT_ENV] = json.dumps(
        {
            "version": 1,
            "run_path": str(run.path),
            "run_id": run.path.name,
            "source_root": str(run.root),
            "source": dict(source),
            "pytest_generation": generation,
            "proof_generation": proof_generation,
            "sha256": digest,
            "request_sha256": request_digest,
            "outcomes_sha256": outcomes_digest,
        }
    )


def _manifest_has_successful_quality(
    run_path: Path,
    root: Path,
    source: Mapping[str, object],
    expected_step: Mapping[str, object],
    request_digest: object,
    outcomes_digest: object,
) -> bool:
    manifest = string_keyed_mapping(
        json.loads(
            _read_run_file(run_path / "manifest.json"),
            object_pairs_hook=unique_json_object,
        )
    )
    if (
        manifest is None
        or manifest.get("outcome") != "running"
        or manifest.get("source_root") != str(root)
        or manifest.get("evidence_mode") != expected_step.get("evidence_mode")
        or manifest.get("git_source_before") != source
    ):
        return False
    steps = manifest.get("steps")
    if not is_object_list(steps):
        return False
    matching = tuple(
        string_keyed_mapping(step)
        for step in steps
        if string_keyed_mapping(step) == expected_step
    )
    validated = tuple(
        record
        for record in (string_keyed_mapping(step) for step in steps)
        if record is not None and record.get("name") == "quality-worker-outcomes"
    )
    if len(matching) != 1 or len(validated) != 1:
        return False
    validation = validated[0]
    checks = validation.get("checks")
    return (
        validation.get("outcome") == "validated"
        and validation.get("request_sha256") == request_digest
        and validation.get("outcomes_sha256") == outcomes_digest
        and is_object_list(checks)
        and "proof-index" in checks
    )


def load_summary(root: Path) -> ProofIndexSummary | None:
    """Load a run-bound passing projection, otherwise leave validation to build_index."""
    bound = load_run_bound_token(
        os.environ.get(PROOF_INDEX_REPORT_ENV),
        os.environ.get(PYTEST_RUNNER_ENV),
        root,
        _TOKEN_FIELDS,
    )
    if bound is None:
        return None
    token, run_path, source = bound
    try:
        if source.get("git_dirty") is not False:
            return None
        step = string_keyed_mapping(
            json.loads(
                _read_run_file(run_path / "quality-independent.json"),
                object_pairs_hook=unique_json_object,
            )
        )
        digest = token["sha256"]
        proof_generation = token["proof_generation"]
        request_digest = token["request_sha256"]
        outcomes_digest = token["outcomes_sha256"]
        if (
            step is None
            or not isinstance(digest, str)
            or not isinstance(proof_generation, str)
            or not isinstance(request_digest, str)
            or not isinstance(outcomes_digest, str)
            or not _successful_step(step, source, root, run_path)
            or step.get(_DIGEST_FIELD) != digest
            or step.get("proof_index_request_sha256") != request_digest
            or step.get("proof_index_outcomes_sha256") != outcomes_digest
            or step.get("proof_generation") != proof_generation
            or not _manifest_has_successful_quality(
                run_path,
                root,
                source,
                step,
                request_digest,
                outcomes_digest,
            )
        ):
            return None
        inputs = _quality_inputs(
            run_path,
            require_comma_release_owner=step.get("evidence_mode") == "acceptance",
        )
        if (
            inputs is None
            or hashlib.sha256(inputs[0]).hexdigest() != request_digest
            or hashlib.sha256(inputs[1]).hexdigest() != outcomes_digest
        ):
            return None
        summary_bytes = _read(run_path / PROOF_INDEX_SUMMARY_NAME)
        if hashlib.sha256(summary_bytes).hexdigest() != digest:
            return None
        return _parse_summary(summary_bytes)
    except (OSError, RuntimeError, ValueError, json.JSONDecodeError):
        return None
