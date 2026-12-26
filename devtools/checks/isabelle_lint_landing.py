"""Bind mandatory Isabelle lint receipts to an ordinary landing."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

from devtools.checks.durable_receipts import (
    ensure_private_run_store,
    require_durable_receipt_root,
    write_durable_receipt,
)
from devtools.checks.isabelle_registry import discover_sessions
from devtools.git_source import git_source

_ROOT = Path("proofs/isabelle")
_SESSION = re.compile(r"(?m)^session\s+([A-Za-z0-9_][A-Za-z0-9_.+-]*)\b")
RECEIPT_ENV = "NUMBER_COMPILER_ISABELLE_LINT_RECEIPTS"


def _git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(
        ("git", "--no-replace-objects", "-C", str(root), *args), timeout=30
    )


def root_blocks(text: str) -> dict[str, str]:
    matches = list(_SESSION.finditer(text))
    blocks = {
        m.group(1): text[
            m.start() : matches[i + 1].start() if i + 1 < len(matches) else len(text)
        ].rstrip()
        for i, m in enumerate(matches)
    }
    if len(matches) != len(blocks):
        raise ValueError("duplicate ROOT session")
    return blocks


def changed_owners(root: Path, base: str, candidate: str) -> frozenset[str]:
    """Identify every current registered owner, rejecting unresolved input changes."""
    declared = discover_sessions(root / _ROOT)
    sessions = {s.name: s for s in declared}
    paths = {
        str(_ROOT / s.directory / (theory + ".thy")): s.name
        for s in declared
        for theory in s.theories
    }
    rows = _git(
        root,
        "diff",
        "--name-status",
        "-z",
        "--no-renames",
        base,
        candidate,
        "--",
        str(_ROOT),
    ).split(b"\0")
    if rows and not rows[-1]:
        rows.pop()
    if len(rows) % 2:
        raise ValueError("malformed Isabelle change inventory")
    owners: set[str] = set()
    for index in range(0, len(rows), 2):
        status, raw = rows[index : index + 2]
        path = os.fsdecode(raw)
        if status not in (b"A", b"M"):
            raise ValueError(f"unsupported Isabelle source change: {path}")
        if path.endswith(".thy"):
            if path not in paths:
                raise ValueError(f"unregistered changed theory: {path}")
            owners.add(paths[path])
        elif Path(path).name == "ROOT":
            before = (
                "" if status == b"A" else _git(root, "show", f"{base}:{path}").decode()
            )
            after = _git(root, "show", f"{candidate}:{path}").decode()
            old, new = root_blocks(before), root_blocks(after)
            if set(old) - set(new):
                raise ValueError("removed sessions require explicit lint scope")
            changed = {name for name, block in new.items() if old.get(name) != block}
            if not changed or not changed <= sessions.keys():
                raise ValueError("ambiguous ROOT edit")
            owners.update(changed)
        else:
            raise ValueError(f"unsupported Isabelle source change: {path}")
    return frozenset(owners)


def artifact_digest(path: Path) -> str:
    if path.is_symlink() or not path.is_file():
        raise ValueError("missing or unsafe lint artifact")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def origin_path(
    root: Path, session: str, source: dict[str, str | bool], *, create: bool
) -> Path:
    store = ensure_private_run_store(root) / "semantic-lint-origins"
    if create:
        store.mkdir(mode=0o700, exist_ok=True)
    if store.is_symlink() or not store.is_dir() or store.stat().st_mode & 0o077:
        raise ValueError("unsafe lint origin store")
    key = hashlib.sha256(
        json.dumps([session, source], sort_keys=True).encode()
    ).hexdigest()
    return store / (key + ".json")


def issue_origin(
    root: Path, directory: Path, session: str, source: dict[str, str | bool]
) -> None:
    """Bind the completed runner report to a private durable origin."""
    from devtools.checks.isabelle_semantic_lint import (
        MANDATORY,
        REVISION,
        SOURCE_SHA256,
    )
    from devtools.checks.process_guard import guard_context_is_live

    if not guard_context_is_live(os.environ) or git_source(root).as_dict() != source:
        raise ValueError("lint origin requires its live clean-source guarded runner")
    report = directory / "lint.json"
    record = {
        "source": source,
        "session": session,
        "component_revision": REVISION,
        "component_sha256": SOURCE_SHA256,
        "rules": sorted(MANDATORY),
        "inventory_sha256": artifact_digest(directory / "inventory.log"),
        "rules_sha256": artifact_digest(directory / "rules.log"),
        "report_sha256": artifact_digest(report),
        "fresh_sha256": artifact_digest(directory / "fresh.log"),
        "lint_log_sha256": artifact_digest(directory / "lint.log"),
    }
    write_durable_receipt(
        origin_path(root, session, source, create=True),
        (json.dumps(record, sort_keys=True) + "\n").encode(),
        root,
    )


def require_receipts(root: Path, base: str, candidate: str) -> None:
    from devtools.checks.isabelle_semantic_lint import (
        MANDATORY,
        REVISION,
        SOURCE_SHA256,
        verify_report,
    )

    owners = changed_owners(root, base, candidate)
    if not owners:
        return
    raw = os.environ.get(RECEIPT_ENV)
    if not raw:
        raise ValueError("missing mandatory Isabelle lint receipts")
    store = require_durable_receipt_root(Path(raw), root)
    source = git_source(root)
    if source.dirty or source.commit != candidate:
        raise ValueError("lint candidate source changed")
    sessions = {s.name: s for s in discover_sessions(root / _ROOT)}
    for name in sorted(owners):
        directory = store / name
        if directory.is_symlink() or not directory.is_dir():
            raise ValueError(f"missing mandatory Isabelle lint receipt: {name}")
        origin = json.loads(
            origin_path(root, name, source.as_dict(), create=False).read_bytes()
        )
        expected = {
            "source": source.as_dict(),
            "session": name,
            "component_revision": REVISION,
            "component_sha256": SOURCE_SHA256,
            "rules": sorted(MANDATORY),
            "inventory_sha256": artifact_digest(directory / "inventory.log"),
            "rules_sha256": artifact_digest(directory / "rules.log"),
            "report_sha256": artifact_digest(directory / "lint.json"),
            "fresh_sha256": artifact_digest(directory / "fresh.log"),
            "lint_log_sha256": artifact_digest(directory / "lint.log"),
        }
        if origin != expected:
            raise ValueError(f"changed or foreign Isabelle lint receipt: {name}")
        report = directory / "lint.json"
        verify_report(
            report,
            {f"{name}.{t}" for t in sessions[name].theories},
            (directory / "lint.log").read_text(),
            0,
        )
