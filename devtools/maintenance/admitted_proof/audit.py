"""Revalidate exact-source AFP receipts and the selected proof dependency graph."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
from threading import Lock

from devtools.checks import proof_turn
from devtools.checks.isabelle_lint_landing import (
    RECEIPT_ENV,
    artifact_digest,
    changed_owners,
    git_proof_snapshot,
    require_receipts,
)
from devtools.checks.isabelle_registry import select_proof_sessions
from devtools.checks.isabelle_syntax import session_dependency_closure
from devtools.git_source import git_source

_ENV_LOCK = Lock()


def _require_with_store(job: proof_turn.Job, base: str, lint: Path) -> None:
    """Use the landing verifier without leaking its process environment change."""
    with _ENV_LOCK:
        previous = os.environ.get(RECEIPT_ENV)
        os.environ[RECEIPT_ENV] = str(lint)
        try:
            require_receipts(job.cwd, base, job.revision)
        finally:
            if previous is None:
                os.environ.pop(RECEIPT_ENV, None)
            else:
                os.environ[RECEIPT_ENV] = previous


def verify_audit(
    job: proof_turn.Job, base: str, lint: Path
) -> tuple[dict[str, tuple[str, list[str]]], str]:
    """Return revalidated root reports and a source-bound dependency digest.

    This audits the registered theory/ROOT/ML dependency projection. It does
    not claim a new kernel build or infer proof success from a prebuilt heap.
    """
    job.check()
    if job.release or not job.roots or len(set(job.roots)) != len(job.roots):
        raise ValueError("audit requires unique explicit affected roots")
    owners = changed_owners(job.cwd, base, job.revision)
    if owners != frozenset(job.roots):
        raise ValueError("audit roots must exactly match changed theory owners")
    _require_with_store(job, base, lint)
    source = git_source(job.cwd)
    if source.dirty or source.commit != job.revision:
        raise ValueError("audit source changed")
    snapshot = git_proof_snapshot(job.cwd, job.revision)
    sessions, selected, _ = select_proof_sessions(
        job.cwd / "proofs" / "isabelle", job.roots
    )
    if tuple(selected) != job.roots:
        raise ValueError("audit session selection changed")
    closure = session_dependency_closure(sessions, selected)
    by_name = {session.name: session for session in sessions}
    if not set(job.roots) <= set(closure):
        raise ValueError("audit dependency closure omitted a root")
    reports: dict[str, tuple[str, list[str]]] = {}
    for name in job.roots:
        ids = sorted(
            f"{name}.{Path(path).stem}"
            for path, owner in snapshot.owners.items()
            if owner == name
        )
        if not ids or len(ids) != len(set(ids)):
            raise ValueError(f"missing or duplicated root theory identities: {name}")
        reports[name] = (artifact_digest(lint / name / "lint.json"), ids)
    closure_set = set(closure)
    scoped_paths = {
        path for path, owner in snapshot.owners.items() if owner in closure_set
    }
    theories = sorted(
        (name, path, list(imports), snapshot.owners[path])
        for name, (path, imports) in snapshot.theories.items()
        if path in scoped_paths
    )
    if {path for _, path, _, _ in theories} != scoped_paths:
        raise ValueError("audit dependency closure contains an unindexed theory")
    resources = sorted(
        (path, sorted(users & scoped_paths))
        for path, users in snapshot.resources.items()
        if users & scoped_paths
    )
    graph = {
        "schema": 1,
        "source": source.as_dict(),
        "roots": list(job.roots),
        "sessions": [
            {
                "name": name,
                "directory": str(by_name[name].directory),
                "parent": by_name[name].parent,
                "dependencies": list(by_name[name].dependencies),
                "theories": list(by_name[name].theories),
            }
            for name in closure
        ],
        "theories": theories,
        "resources": resources,
    }
    digest = hashlib.sha256(
        json.dumps(graph, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    # Catch changes to source or origin-bound reports during graph construction.
    _require_with_store(job, base, lint)
    if git_source(job.cwd) != source or any(
        artifact_digest(lint / name / "lint.json") != report[0]
        for name, report in reports.items()
    ):
        raise ValueError("audit inputs changed during verification")
    job.check()
    return reports, digest
