"""Synthetic native proof-turn receipts exercise admission without Isabelle."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from types import SimpleNamespace
from typing import Any
from unittest.mock import Mock

import pytest

from devtools.checks import proof_turn
from devtools.checks.isabelle_preflight import proof_build_command
from devtools.checks.isabelle_session_inventory import (
    ISABELLE_TOOL_ENVIRONMENT,
    isabelle_environment_command,
)
from devtools.checks.isabelle_session_watchdog import session_build_summary
from devtools.maintenance.admitted_proof import kernel


@dataclass
class TurnFixture:
    job: proof_turn.Job
    logs: Path
    receipt: Path
    turn: dict[str, Any]
    manifest: dict[str, Any]
    records: dict[str, dict[str, Any]]
    outputs: dict[str, str]

    def persist(self) -> None:
        (self.logs / "turn.json").write_text(json.dumps(self.turn), encoding="utf-8")
        (self.logs / "acceptance.log").write_text(f"{self.receipt}\n", encoding="utf-8")
        self.manifest["steps"] = [
            *self.records.values(),
            *[row for row in self.manifest["steps"] if row["name"] not in self.records],
        ]
        (self.receipt / "manifest.json").write_text(
            json.dumps(self.manifest), encoding="utf-8"
        )
        for name, record in self.records.items():
            (self.receipt / f"{name}.json").write_text(
                json.dumps(record), encoding="utf-8"
            )
            (self.receipt / f"{name}.log").write_text(
                self.outputs[name], encoding="utf-8"
            )


@pytest.fixture
def turn(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> TurnFixture:
    root = tmp_path / "source"
    receipt = root / "results" / "runs" / "accepted"
    receipt.mkdir(parents=True)
    logs = tmp_path / "turn"
    logs.mkdir()
    cache = tmp_path / "cache"
    executable = tmp_path / "isabelle"
    revision = "a" * 40
    job = proof_turn.Job(root, revision, executable, cache, roots=("Root",))
    source = {
        "git_commit": revision,
        "git_tree": "b" * 40,
        "git_object_format": "sha1",
        "git_dirty": False,
    }
    selection = ("-d", str(cache / "worktree" / "proofs" / "isabelle"), "Root")
    sessions = (SimpleNamespace(name="Root"), SimpleNamespace(name="Import"))
    monkeypatch.setattr(proof_turn.Job, "check", Mock(return_value=None))
    monkeypatch.setattr(
        proof_turn.Job,
        "cold",
        Mock(return_value=(("Root",), ("Root",), ("Import", "Root"))),
    )
    monkeypatch.setattr(
        kernel,
        "select_proof_sessions",
        Mock(return_value=(sessions, ("Root",), selection)),
    )
    monkeypatch.setattr(proof_turn, "settings_digest", Mock(return_value="settings"))
    monkeypatch.setattr(
        kernel,
        "git_source",
        Mock(return_value=SimpleNamespace(as_dict=Mock(return_value=source))),
    )
    outputs = {
        "isabelle-version": "Isabelle2026\n",
        "proof-session-inventory": "HOL\nImport\nRoot\n",
        "proof-session-build-inventory": "HOL\nRoot\n",
        "proofs": "Running Root\nFinished Root (00:00:01 elapsed time)\n",
    }
    commands = {
        "isabelle-version": (str(executable), "version"),
        "proof-session-inventory": isabelle_environment_command(
            str(executable), ISABELLE_TOOL_ENVIRONMENT, ("sessions", *selection)
        ),
        "proof-session-build-inventory": isabelle_environment_command(
            str(executable), ISABELLE_TOOL_ENVIRONMENT, ("sessions", "-b", *selection)
        ),
        "proofs": proof_build_command(str(executable), selection),
    }
    records: dict[str, dict[str, Any]] = {}
    for name, output in outputs.items():
        records[name] = {
            "name": name,
            "outcome": "completed",
            "process_outcome": "completed",
            "child_returncode": 0,
            "cleanup_confirmed": True,
            "git_source_before": source,
            "git_source_after": source,
            "git_state_stable_for_mode": True,
            "log_complete": True,
            "log_omitted": False,
            "output_bytes": len(output.encode()),
            "promoted_log_sha256": hashlib.sha256(output.encode()).hexdigest(),
            "command": list(commands[name]),
        }
    records["proofs"].update(
        selected_root_sessions=["Root"],
        session_build_inventory=["HOL", "Root"],
        session_import_inventory=["HOL", "Import", "Root"],
    )
    summary = session_build_summary(outputs["proofs"], ("HOL", "Root"), succeeded=True)
    manifest = {
        "git_source_before": source,
        "git_source_after": source,
        "git_identity_unchanged": True,
        "evidence_mode": "acceptance",
        "outcome": "completed",
        "acceptance_verified": True,
        "steps": [
            {
                "name": "isabelle-version-observation",
                "outcome": "observed",
                "tool_versions": {"isabelle": "Isabelle2026"},
            },
            {
                "name": "proof-session-import-inventory-parse",
                "outcome": "accepted",
                "required_project_sessions": ["Import", "Root"],
                "native_inventory": ["HOL", "Import", "Root"],
            },
            {
                "name": "proof-session-build-inventory-parse",
                "outcome": "accepted",
                "required_project_sessions": ["Root"],
                "native_inventory": ["HOL", "Root"],
            },
            {"name": "proof-build-session-summary", "outcome": "observed", **summary},
        ],
    }
    value = TurnFixture(
        job,
        logs,
        receipt,
        {
            "outcome": "accepted",
            "revision": revision,
            "roots": ["Root"],
            "settings": "settings",
            "version": "Isabelle2026",
            "receipt": str(receipt),
        },
        manifest,
        records,
        outputs,
    )
    value.persist()
    return value


def test_kernel_reopens_complete_native_closure(turn: TurnFixture) -> None:
    first = kernel.verify_kernel(turn.job, turn.logs)
    assert len(first) == 64 and int(first, 16) >= 0
    assert kernel.verify_kernel(turn.job, turn.logs) == first


@pytest.mark.parametrize(
    ("field", "wrong"),
    (
        ("outcome", "prebuilt"),
        ("revision", "f" * 40),
        ("roots", ["Other"]),
        ("settings", "wrong"),
        ("version", "other"),
    ),
)
def test_kernel_rejects_foreign_or_incomplete_turn(
    turn: TurnFixture, field: str, wrong: object
) -> None:
    turn.turn[field] = wrong
    turn.persist()
    with pytest.raises(ValueError):
        kernel.verify_kernel(turn.job, turn.logs)


@pytest.mark.parametrize(
    ("field", "wrong"),
    (
        ("acceptance_verified", False),
        ("git_identity_unchanged", False),
        ("outcome", "failed"),
        ("evidence_mode", "development"),
    ),
)
def test_kernel_rejects_nonaccepted_source(
    turn: TurnFixture, field: str, wrong: object
) -> None:
    turn.manifest[field] = wrong
    turn.persist()
    with pytest.raises(ValueError, match="clean accepted source"):
        kernel.verify_kernel(turn.job, turn.logs)


@pytest.mark.parametrize(
    ("field", "wrong"),
    (
        ("cleanup_confirmed", False),
        ("child_returncode", 1),
        ("log_complete", False),
        ("git_state_stable_for_mode", False),
    ),
)
def test_kernel_rejects_incomplete_native_guard(
    turn: TurnFixture, field: str, wrong: object
) -> None:
    turn.records["proofs"][field] = wrong
    turn.persist()
    with pytest.raises(ValueError, match="guard"):
        kernel.verify_kernel(turn.job, turn.logs)


def test_kernel_rejects_tampered_native_output(turn: TurnFixture) -> None:
    (turn.receipt / "proofs.log").write_text("Finished Other\n", encoding="utf-8")
    with pytest.raises(ValueError, match="output"):
        kernel.verify_kernel(turn.job, turn.logs)


def test_kernel_rejects_stale_selection_and_no_build(turn: TurnFixture) -> None:
    turn.records["proofs"]["selected_root_sessions"] = ["Other"]
    turn.persist()
    with pytest.raises(ValueError, match="command or inventory"):
        kernel.verify_kernel(turn.job, turn.logs)
    turn.records["proofs"]["selected_root_sessions"] = ["Root"]
    turn.records["proofs"]["command"].insert(-1, "-n")
    turn.persist()
    with pytest.raises(ValueError, match="command or inventory"):
        kernel.verify_kernel(turn.job, turn.logs)


def test_kernel_rejects_native_import_omission(turn: TurnFixture) -> None:
    output = "HOL\nRoot\n"
    turn.outputs["proof-session-inventory"] = output
    record = turn.records["proof-session-inventory"]
    record["output_bytes"] = len(output.encode())
    record["promoted_log_sha256"] = hashlib.sha256(output.encode()).hexdigest()
    turn.persist()
    with pytest.raises(ValueError, match="omitted requested sessions"):
        kernel.verify_kernel(turn.job, turn.logs)


def test_kernel_rejects_unsafe_or_missing_receipt(turn: TurnFixture) -> None:
    path = turn.receipt / "proofs.json"
    data = path.read_bytes()
    path.unlink()
    target = turn.logs / "foreign.json"
    target.write_bytes(data)
    path.symlink_to(target)
    with pytest.raises(OSError):
        kernel.verify_kernel(turn.job, turn.logs)


def test_kernel_rejects_failed_native_session_even_with_guard_success(
    turn: TurnFixture,
) -> None:
    output = "Running Root\nFailed Root\n"
    turn.outputs["proofs"] = output
    turn.records["proofs"]["output_bytes"] = len(output.encode())
    turn.records["proofs"]["promoted_log_sha256"] = hashlib.sha256(
        output.encode()
    ).hexdigest()
    turn.persist()
    with pytest.raises(ValueError, match="complete native closure"):
        kernel.verify_kernel(turn.job, turn.logs)


def test_kernel_rejects_inventory_from_foreign_cache(turn: TurnFixture) -> None:
    command = turn.records["proof-session-build-inventory"]["command"]
    command[-2] = "/foreign/proofs/isabelle"
    turn.persist()
    with pytest.raises(ValueError, match="inventory command differs"):
        kernel.verify_kernel(turn.job, turn.logs)


def test_kernel_rejects_receipt_record_disagreement(turn: TurnFixture) -> None:
    path = turn.receipt / "proofs.json"
    record = json.loads(path.read_text(encoding="utf-8"))
    record["cleanup_confirmed"] = False
    path.write_text(json.dumps(record), encoding="utf-8")
    with pytest.raises(ValueError, match="guard"):
        kernel.verify_kernel(turn.job, turn.logs)
