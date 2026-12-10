"""Run-bound proof-index reuse is bounded and fails closed."""

from __future__ import annotations

import hashlib
import json
import sys
from collections.abc import Mapping
from pathlib import Path

import pytest

from devtools.checks import isabelle_proof_index, policy_report_handoff
from devtools.checks import proof_index_report_handoff as handoff
from devtools.checks.validation_policy import PYTEST_RUNNER_ENV
from devtools.git_source import GitSource
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import (
    string_keyed_mapping,
)


def _fixed_git_source(_root: Path) -> GitSource:
    return GitSource("commit-id", "tree-id", "sha1", False)


def _empty_tool_versions(_root: Path) -> dict[str, str]:
    return {}


def _run_with_handoff(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    *,
    acceptance: bool = False,
) -> tuple[EvidenceRun, dict[str, str], Mapping[str, object]]:
    monkeypatch.setattr("devtools.git_source.git_source", _fixed_git_source)
    monkeypatch.setattr("devtools.runs.tool_versions", _empty_tool_versions)
    monkeypatch.setattr(policy_report_handoff, "git_source", _fixed_git_source)
    root = tmp_path / "source"
    root.mkdir()
    run = EvidenceRun(
        root=root,
        output_dir=tmp_path / "run-proof-index",
        evidence_mode="acceptance" if acceptance else "development",
    )
    source_value = run.manifest["git_source_before"]
    source_mapping = string_keyed_mapping(source_value)
    assert source_mapping is not None
    source: Mapping[str, object] = source_mapping
    summary: dict[str, object] = {
        "schema_version": 2,
        "comma_release_owner": {"status": "PASS", "violations": []},
    }
    summary_bytes = json.dumps(summary, sort_keys=True).encode("utf-8")
    (run.path / handoff.PROOF_INDEX_SUMMARY_NAME).write_bytes(summary_bytes)

    names = ("dependency-consistency", "ruff", "format", "docs", "proof-index")
    commands: list[tuple[str, tuple[str, ...]]] = [
        (name, ("checker", name)) for name in names[:-1]
    ]
    commands.append(
        (
            "proof-index",
            handoff.proof_index_command(
                run.path / handoff.PROOF_INDEX_SUMMARY_NAME,
                require_comma_release_owner=acceptance,
            ),
        )
    )
    request_bytes = json.dumps(
        {"workers": 5, "commands": commands, "scratch": str(tmp_path / "scratch")}
    ).encode("utf-8")
    outcomes_bytes = json.dumps(
        [{"name": name, "returncode": 0, "wall_seconds": 0.01} for name in names]
    ).encode("utf-8")
    (run.path / "quality-request.json").write_bytes(request_bytes)
    outcomes_path = run.path / "quality-workers"
    outcomes_path.mkdir()
    (outcomes_path / "outcomes.json").write_bytes(outcomes_bytes)

    record: dict[str, object] = {
        "name": "quality-independent",
        "outcome": "completed",
        "process_outcome": "completed",
        "child_returncode": 0,
        "cleanup_confirmed": True,
        "command": [
            sys.executable,
            "-m",
            "devtools.checks.release",
            "--worker-plan",
            str(run.path / "quality-request.json"),
        ],
        "execution_mode": "parallel-quality",
        "checks": list(names),
        "evidence_mode": "acceptance" if acceptance else "development",
        "git_source_before": source,
        "git_source_after": source,
        "git_state_stable_for_mode": True,
        "proof_generation": "proof-generation",
    }
    handoff.bind_report(run, "quality-independent", record)
    assert isinstance(record.get("proof_index_summary_sha256"), str)
    (run.path / "quality-independent.json").write_text(
        json.dumps(record), encoding="utf-8"
    )
    run.record(record)
    run.record(
        {
            "name": "quality-worker-outcomes",
            "outcome": "validated",
            "checks": list(names),
            "request_sha256": hashlib.sha256(request_bytes).hexdigest(),
            "outcomes_sha256": hashlib.sha256(outcomes_bytes).hexdigest(),
        }
    )
    environment: dict[str, str] = {}
    generation = "pytest-generation"
    handoff.configure(run, "all", True, source, generation, environment)
    assert handoff.PROOF_INDEX_REPORT_ENV in environment
    monkeypatch.setenv(PYTEST_RUNNER_ENV, generation)
    monkeypatch.setenv(
        handoff.PROOF_INDEX_REPORT_ENV,
        environment[handoff.PROOF_INDEX_REPORT_ENV],
    )
    return run, environment, source


@pytest.mark.parametrize("acceptance", [False, True])
def test_quality_handoff_uses_exact_clean_run_and_expires_at_finish(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, acceptance: bool
) -> None:
    run, _environment, _source = _run_with_handoff(
        tmp_path, monkeypatch, acceptance=acceptance
    )
    try:
        assert handoff.load_summary(run.root) == (2, "PASS", ())
        run.finish("completed")
        assert handoff.load_summary(run.root) is None
    finally:
        if not run.closed:
            run.finish("completed")


@pytest.mark.parametrize(
    "fault",
    (
        "pytest-generation",
        "proof-generation",
        "source-tree",
        "summary-bytes",
        "worker-outcome",
        "validation-record",
        "wrong-child-command",
        "unhashable-mode",
        "unhashable-outcome-name",
    ),
)
def test_quality_handoff_rejects_stale_or_mismatched_evidence(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, fault: str
) -> None:
    run, environment, _source = _run_with_handoff(tmp_path, monkeypatch)
    try:
        if fault == "pytest-generation":
            monkeypatch.setenv(PYTEST_RUNNER_ENV, "different-generation")
        elif fault in {"proof-generation", "source-tree"}:
            token = json.loads(environment[handoff.PROOF_INDEX_REPORT_ENV])
            if fault == "proof-generation":
                token["proof_generation"] = "stale-proof-generation"
            else:
                token["source"]["git_tree"] = "stale-tree"
            environment[handoff.PROOF_INDEX_REPORT_ENV] = json.dumps(token)
        elif fault == "summary-bytes":
            path = run.path / handoff.PROOF_INDEX_SUMMARY_NAME
            path.write_text('{"schema_version":2}', encoding="utf-8")
        elif fault == "worker-outcome":
            path = run.path / "quality-workers" / "outcomes.json"
            outcomes = json.loads(path.read_text(encoding="utf-8"))
            outcomes[-1]["returncode"] = 1
            path.write_text(json.dumps(outcomes), encoding="utf-8")
        elif fault == "validation-record":
            run.record(
                {
                    "name": "quality-worker-outcomes",
                    "outcome": "rejected",
                    "checks": ["proof-index"],
                    "request_sha256": "0" * 64,
                    "outcomes_sha256": "0" * 64,
                }
            )
        elif fault == "unhashable-mode":
            path = run.path / "quality-independent.json"
            record = json.loads(path.read_text(encoding="utf-8"))
            record["evidence_mode"] = []
            path.write_text(json.dumps(record), encoding="utf-8")
        elif fault == "unhashable-outcome-name":
            path = run.path / "quality-workers" / "outcomes.json"
            outcomes = json.loads(path.read_text(encoding="utf-8"))
            outcomes[0]["name"] = []
            path.write_text(json.dumps(outcomes), encoding="utf-8")
        else:
            path = run.path / "quality-request.json"
            request = json.loads(path.read_text(encoding="utf-8"))
            for row in request["commands"]:
                if row[0] == "proof-index":
                    row[1][-1] = "different-summary.json"
            path.write_text(json.dumps(request), encoding="utf-8")
        monkeypatch.setenv(
            handoff.PROOF_INDEX_REPORT_ENV,
            environment[handoff.PROOF_INDEX_REPORT_ENV],
        )
        assert handoff.load_summary(run.root) is None
    finally:
        if not run.closed:
            run.finish("completed")


def test_summary_projection_does_not_replace_standalone_proof_index_build(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    calls = 0
    complete_index: dict[str, object] = {
        "schema_version": 2,
        "sessions": [],
        "theories": [],
        "comma_release_owner": {"status": "PASS", "violations": ()},
        "source_analysis": {},
    }

    def build_index() -> dict[str, object]:
        nonlocal calls
        calls += 1
        return complete_index

    monkeypatch.setattr(isabelle_proof_index, "build_index", build_index)
    output = tmp_path / handoff.PROOF_INDEX_SUMMARY_NAME
    monkeypatch.setattr(
        sys,
        "argv",
        ["proof-index", "--release-summary-json", str(output)],
    )

    assert isabelle_proof_index.main() == 0
    assert calls == 1
    assert json.loads(output.read_text(encoding="utf-8")) == {
        "schema_version": 2,
        "comma_release_owner": {"status": "PASS", "violations": []},
    }
