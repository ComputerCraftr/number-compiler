"""Synthetic source-bound AFP receipt checks for an admitted proof turn."""

import hashlib
import json
from dataclasses import replace
from pathlib import Path
from unittest.mock import Mock

import pytest

from devtools.checks import isabelle_lint_landing as landing
from devtools.checks.isabelle_semantic_lint import MANDATORY, REVISION, SOURCE_SHA256
from devtools.checks.isabelle_syntax import Session
from devtools.checks.proof_turn import Job
from devtools.git_source import GitSource
from devtools.maintenance.admitted_proof import audit


@pytest.fixture
def audit_fixture(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> tuple[Job, Path, Path]:
    root = tmp_path.resolve()
    lint = root / "lint"
    directory = lint / "A"
    directory.mkdir(parents=True)
    (directory / "lint.json").write_text(
        json.dumps(
            {
                "reports": [
                    {"theory": "A.T", "results": []},
                    {"theory": "A.U", "results": []},
                ]
            }
        )
    )
    for name in ("fresh.log", "lint.log", "inventory.log", "rules.log"):
        (directory / name).write_text("clean\n")
    origin = root / "origin.json"
    source = GitSource("head", "tree", "sha1", False)
    snapshot = landing.ProofSnapshot(
        {"proofs/isabelle/x/T.thy": "A", "proofs/isabelle/x/U.thy": "A"},
        {
            "T": ("proofs/isabelle/x/T.thy", ("HOL.Main",)),
            "U": ("proofs/isabelle/x/U.thy", ("T",)),
        },
        {},
        frozenset({"A"}),
    )
    sessions = (Session("A", Path("x"), "HOL", (), ("T", "U")),)
    monkeypatch.setattr(Job, "check", Mock())
    monkeypatch.setattr(audit, "changed_owners", Mock(return_value=frozenset({"A"})))
    monkeypatch.setattr(landing, "changed_owners", Mock(return_value=frozenset({"A"})))
    monkeypatch.setattr(audit, "git_source", Mock(return_value=source))
    monkeypatch.setattr(landing, "git_source", Mock(return_value=source))
    monkeypatch.setattr(audit, "git_proof_snapshot", Mock(return_value=snapshot))
    monkeypatch.setattr(landing, "git_proof_snapshot", Mock(return_value=snapshot))
    monkeypatch.setattr(
        audit, "select_proof_sessions", Mock(return_value=(sessions, ("A",), ()))
    )
    monkeypatch.setattr(
        landing, "require_durable_receipt_root", Mock(return_value=lint)
    )
    monkeypatch.setattr(landing, "origin_path", Mock(return_value=origin))
    job = Job(root, "head", root / "isabelle", root / "cache", ("A",))
    _write_origin(origin, directory, source)
    return job, lint, origin


def _write_origin(origin: Path, directory: Path, source: GitSource) -> None:
    record = {
        "source": source.as_dict(),
        "session": "A",
        "component_revision": REVISION,
        "component_sha256": SOURCE_SHA256,
        "rules": sorted(MANDATORY),
        **{
            key: landing.artifact_digest(directory / name)
            for key, name in (
                ("inventory_sha256", "inventory.log"),
                ("rules_sha256", "rules.log"),
                ("report_sha256", "lint.json"),
                ("fresh_sha256", "fresh.log"),
                ("lint_log_sha256", "lint.log"),
            )
        },
    }
    origin.write_text(json.dumps(record))


def test_verified_audit_binds_exact_theories_and_dependency_graph(
    audit_fixture: tuple[Job, Path, Path], monkeypatch: pytest.MonkeyPatch
) -> None:
    job, lint, _ = audit_fixture
    monkeypatch.setenv(landing.RECEIPT_ENV, "prior-store")
    reports, digest = audit.verify_audit(job, "base", lint)
    assert reports == {
        "A": (
            hashlib.sha256((lint / "A" / "lint.json").read_bytes()).hexdigest(),
            ["A.T", "A.U"],
        )
    }
    assert len(digest) == 64
    assert audit.verify_audit(job, "base", lint) == (reports, digest)
    assert __import__("os").environ[landing.RECEIPT_ENV] == "prior-store"


def test_audit_rejects_omitted_or_unrelated_roots(
    audit_fixture: tuple[Job, Path, Path],
) -> None:
    job, lint, _ = audit_fixture
    for roots in (("B",), ("A", "B"), ("A", "A"), ()):
        with pytest.raises(ValueError):
            audit.verify_audit(replace(job, roots=roots), "base", lint)


@pytest.mark.parametrize(
    "damage", ("changed", "missing", "duplicate", "finding", "rebuild")
)
def test_audit_rejects_changed_or_incomplete_afp_evidence(
    audit_fixture: tuple[Job, Path, Path], damage: str
) -> None:
    job, lint, origin = audit_fixture
    directory = lint / "A"
    report = directory / "lint.json"
    source = GitSource("head", "tree", "sha1", False)
    rows: list[dict[str, object]] = [
        {"theory": "A.T", "results": []},
        {"theory": "A.U", "results": []},
    ]
    if damage == "changed":
        report.write_text("{}")
        with pytest.raises(ValueError, match="changed or foreign"):
            audit.verify_audit(job, "base", lint)
        return
    if damage == "missing":
        rows.pop()
    elif damage == "duplicate":
        rows[1] = rows[0]
    elif damage == "finding":
        rows[0]["results"] = [
            {"name": "unfinished_proof", "severity": "error", "startPosition": 1}
        ]
    else:
        (directory / "lint.log").write_text("Building A ...\n")
    report.write_text(json.dumps({"reports": rows}))
    _write_origin(origin, directory, source)
    with pytest.raises(ValueError):
        audit.verify_audit(job, "base", lint)
