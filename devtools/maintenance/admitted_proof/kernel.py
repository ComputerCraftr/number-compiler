"""Independently check the exact accepted native Isabelle proof turn."""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping
from pathlib import Path

from devtools.checks import proof_turn
from devtools.checks.durable_receipts import read_validated_scratch
from devtools.checks.isabelle_preflight import proof_build_command
from devtools.checks.isabelle_registry import select_proof_sessions
from devtools.checks.isabelle_session_inventory import (
    ISABELLE_TOOL_ENVIRONMENT,
    isabelle_environment_command,
)
from devtools.checks.isabelle_session_watchdog import (
    parse_session_inventory,
    session_build_summary,
)
from devtools.git_source import git_source
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)

_MAX_FILE = 8 * 1024 * 1024


def _object(data: bytes, label: str) -> Mapping[str, object]:
    decoded: object = json.loads(data)
    result = string_keyed_mapping(decoded)
    if result is None:
        raise ValueError(f"{label} is not an object")
    return result


def _step(manifest: Mapping[str, object], name: str) -> Mapping[str, object]:
    steps = manifest.get("steps")
    if not is_object_list_instance(steps):
        raise ValueError("proof manifest has no step list")
    matches: list[Mapping[str, object]] = []
    for raw in steps:
        row = string_keyed_mapping(raw)
        if row is None:
            raise ValueError("proof manifest has a malformed step")
        if row.get("name") == name:
            matches.append(row)
    if len(matches) != 1:
        raise ValueError(f"proof manifest has no unique {name}")
    return matches[0]


def verify_kernel(job: proof_turn.Job, logs: Path) -> str:
    """Return a digest only for a complete, exact-source accepted proof turn.

    A frontier/prebuilt turn is never proof of the original job. Native session
    inventories and build output are reopened and parsed, not inferred from the
    turn's status. Reused heaps are permitted only by the successful native
    build's normal Isabelle freshness checks.
    """
    job.check()
    roots, parents, imports = job.cold()
    declared, selected, _ = select_proof_sessions(
        job.cwd / "proofs" / "isabelle", job.roots
    )
    selection = ("-d", str(job.cache / "worktree" / "proofs" / "isabelle"), *selected)
    if roots != selected or logs.is_symlink() or not logs.is_dir():
        raise ValueError("proof turn scope or log directory changed")
    artifacts: dict[str, str] = {}
    paths: dict[str, Path] = {}

    def read(path: Path, label: str) -> bytes:
        data, digest = read_validated_scratch(path, _MAX_FILE)
        artifacts[label] = digest
        paths[label] = path
        return data

    turn = _object(read(logs / "turn.json", "turn"), "proof turn")
    if (
        turn.get("outcome") != "accepted"
        or turn.get("revision") != job.revision
        or turn.get("roots") != list(job.roots)
        or turn.get("settings") != proof_turn.settings_digest(job)
        or type(turn.get("version")) is not str
        or not turn.get("version")
        or type(turn.get("receipt")) is not str
    ):
        raise ValueError("proof turn is not the exact accepted job")
    receipt_text = turn["receipt"]
    assert isinstance(receipt_text, str)
    receipt = proof_turn.turn_receipt_path(job, False, Path(receipt_text))
    if Path(receipt_text) != receipt:
        raise ValueError("proof receipt path is not canonical")
    acceptance = read(logs / "acceptance.log", "acceptance-log").decode("utf-8")
    if not acceptance.splitlines() or acceptance.splitlines()[-1] != str(receipt):
        raise ValueError("proof turn and acceptance output name different receipts")
    manifest = _object(read(receipt / "manifest.json", "manifest"), "manifest")
    current = git_source(job.cwd).as_dict()
    if (
        current.get("git_dirty") is not False
        or current.get("git_commit") != job.revision
        or manifest.get("git_source_before") != current
        or manifest.get("git_source_after") != current
        or manifest.get("git_identity_unchanged") is not True
        or manifest.get("evidence_mode") != "acceptance"
        or manifest.get("outcome") != "completed"
        or manifest.get("acceptance_verified") is not True
    ):
        raise ValueError("proof receipt is not a clean accepted source")

    def guarded(name: str) -> tuple[Mapping[str, object], str]:
        record = _step(manifest, name)
        stored = _object(read(receipt / f"{name}.json", name + "-record"), name)
        if (
            record != stored
            or record.get("outcome") != "completed"
            or record.get("process_outcome") != "completed"
            or record.get("child_returncode") != 0
            or record.get("cleanup_confirmed") is not True
            or record.get("git_source_before") != current
            or record.get("git_source_after") != current
            or record.get("git_state_stable_for_mode") is not True
            or record.get("log_omitted") is not False
            or record.get("log_complete") is not True
        ):
            raise ValueError(f"{name} guard is not a completed exact-source run")
        content = read(receipt / f"{name}.log", name + "-log")
        if record.get("output_bytes") != len(content):
            raise ValueError(f"{name} output length differs")
        promoted = record.get("promoted_log_sha256")
        if promoted is not None and promoted != artifacts[name + "-log"]:
            raise ValueError(f"{name} promoted output hash differs")
        log_hash = record.get("log_sha256")
        if log_hash is not None and log_hash != artifacts[name + "-log"]:
            raise ValueError(f"{name} output hash differs")
        return record, content.decode("utf-8")

    version_record, version_log = guarded("isabelle-version")
    observed = _step(manifest, "isabelle-version-observation")
    if (
        version_record.get("command") != [str(job.executable), "version"]
        or version_log.strip() != turn["version"]
        or observed.get("outcome") != "observed"
        or observed.get("tool_versions") != {"isabelle": turn["version"]}
    ):
        raise ValueError("proof Isabelle version identity differs")
    local = {session.name for session in declared}
    inventories: dict[str, tuple[str, ...]] = {}
    for kind, required in (("import", imports), ("build", parents)):
        name = (
            "proof-session-inventory"
            if kind == "import"
            else "proof-session-build-inventory"
        )
        inventory_record, output = guarded(name)
        flags = () if kind == "import" else ("-b",)
        native_command = isabelle_environment_command(
            str(job.executable),
            ISABELLE_TOOL_ENVIRONMENT,
            ("sessions", *flags, *selection),
        )
        if inventory_record.get("command") != list(native_command):
            raise ValueError(f"proof {kind} inventory command differs")
        parsed = parse_session_inventory(output, required)
        metadata = _step(manifest, f"proof-session-{kind}-inventory-parse")
        if (
            (set(parsed) & local) != set(required)
            or metadata.get("outcome") != "accepted"
            or metadata.get("required_project_sessions") != list(required)
            or metadata.get("native_inventory") != list(parsed)
        ):
            raise ValueError(f"proof {kind} native closure differs")
        inventories[kind] = parsed

    proof, output = guarded("proofs")
    command = proof.get("command")
    expected = proof_build_command(str(job.executable), selection)
    # Optional profiling assignments may be inserted before the second
    # executable, but the build command and selected session suffix are exact.
    env_end = 2 + len(ISABELLE_TOOL_ENVIRONMENT)
    suffix = expected[env_end:]
    if (
        not is_object_list_instance(command)
        or any(type(arg) is not str for arg in command)
        or command[:env_end] != list(expected[:env_end])
        or command[-len(suffix) :] != list(suffix)
        or any(
            not isinstance(arg, str)
            or not arg.startswith(
                (
                    "ISABELLE_PROOF_PROFILE_LOG=",
                    "NUMBER_COMPILER_PROOF_PROGRESS=",
                    "NUMBER_COMPILER_PROOF_PROGRESS_RUN=",
                    "NUMBER_COMPILER_PROOF_PROGRESS_PATH=",
                )
            )
            for arg in command[env_end : -len(suffix)]
        )
        or "-n" in command
        or proof.get("selected_root_sessions") != list(roots)
        or proof.get("session_build_inventory") != list(inventories["build"])
        or proof.get("session_import_inventory") != list(inventories["import"])
    ):
        raise ValueError("proof build command or inventory differs")
    summary = _step(manifest, "proof-build-session-summary")
    actual = session_build_summary(output, inventories["build"], succeeded=True)
    if (
        summary.get("outcome") != "observed"
        or any(summary.get(key) != value for key, value in actual.items())
        or actual["failed_sessions"] != []
        or actual["unmatched_native_session_statuses"] != []
        or actual["not_attempted_or_unclassified_sessions"] != []
        or actual["over_budget_finished_sessions"] != []
    ):
        raise ValueError("proof build log does not verify a complete native closure")
    if job.release:
        from devtools.checks.release_lane_evidence import load_lane_receipt

        lane = load_lane_receipt(receipt, job.cwd, "proofs")
        authority = json.dumps(
            {"origin": lane.origin, "validation": lane.validation},
            sort_keys=True,
            separators=(",", ":"),
        ).encode()
        artifacts["release-lane-authority"] = hashlib.sha256(authority).hexdigest()
    for label, path in paths.items():
        if read_validated_scratch(path, _MAX_FILE)[1] != artifacts[label]:
            raise ValueError(f"proof evidence changed during verification: {label}")
    job.check()
    if proof_turn.settings_digest(job) != turn["settings"]:
        raise ValueError("proof settings changed while reopening evidence")
    encoded = json.dumps(artifacts, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()
