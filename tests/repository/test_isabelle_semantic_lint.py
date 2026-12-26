"""AFP mandatory results must cover the requested session even when clean."""

import json
from pathlib import Path

import pytest

from devtools.checks.isabelle_semantic_lint import verify_component, verify_report


def test_mandatory_checks_require_complete_snapshot(tmp_path: Path) -> None:
    report = tmp_path / "results.json"
    theories = {"S.A", "S.B"}
    clean: dict[str, object] = {"theory": "S.A", "results": []}
    issue = {"name": "unfinished_proof", "severity": "error", "startPosition": "1:1"}
    other = {"theory": "S.B", "results": [issue]}
    with pytest.raises(FileNotFoundError):
        verify_report(report, theories, "", 0)
    with pytest.raises(ValueError, match="sources"):
        verify_component(tmp_path)
    for rows in ([clean], [clean, clean], [clean, other, other]):
        report.write_text(json.dumps({"reports": rows}))
        with pytest.raises(ValueError, match="duplicated"):
            verify_report(report, theories, "", 0)
    report.write_text(json.dumps({"reports": [clean, other]}))
    assert verify_report(report, theories, "", 1) == 1
    with pytest.raises(ValueError, match="exit"):
        verify_report(report, theories, "", 0)
    issue["name"] = "unselected"
    report.write_text(json.dumps({"reports": [clean, other]}))
    with pytest.raises(ValueError, match="rule"):
        verify_report(report, theories, "", 1)
    other["results"] = []
    report.write_text(json.dumps({"reports": [clean, other]}))
    for log in ("Theory S.A missing", "Building S ...", "Running S ..."):
        with pytest.raises(ValueError, match="snapshot"):
            verify_report(report, theories, log, 0)
    assert verify_report(report, theories, "", 0) == 0
