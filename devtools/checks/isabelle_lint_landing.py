"""Bind mandatory Isabelle lint receipts to an ordinary landing."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

from devtools.checks.durable_receipts import (
    ensure_private_run_store,
    require_durable_receipt_root,
    write_durable_receipt,
)
from devtools.checks.isabelle_format_ratchet import DEFAULT_ISABELLE, lex_batch
from devtools.checks.isabelle_proof_index import (
    ml_file_references,
    session_local_import_owners,
)
from devtools.checks.isabelle_registry import discover_sessions
from devtools.checks.isabelle_syntax import parse_sessions, parse_theory_header
from devtools.checks.ownership_policy import check_isabelle_resource_owner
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


@dataclass(frozen=True)
class ProofSnapshot:
    owners: dict[str, str]
    theories: dict[str, tuple[str, tuple[str, ...]]]
    resources: dict[str, frozenset[str]]
    sessions: frozenset[str]


def git_proof_snapshot(root: Path, revision: str) -> ProofSnapshot:
    """Read theory ownership and ML_file targets from exact Git blobs."""
    inventory = _git(root, "ls-tree", "-rz", "--name-only", revision, "--", str(_ROOT))
    paths = [os.fsdecode(p) for p in inventory.split(b"\0") if p]
    selected = [p for p in paths if p.endswith(".thy") or Path(p).name == "ROOT"]
    if any("\n" in p for p in selected):
        raise ValueError("unsupported newline in proof path")
    request = "".join(f"{revision}:{path}\n" for path in selected).encode()
    output = subprocess.run(
        ("git", "--no-replace-objects", "-C", str(root), "cat-file", "--batch"),
        input=request,
        check=True,
        capture_output=True,
        timeout=60,
    ).stdout
    blobs: dict[str, str] = {}
    position = 0
    for path in selected:
        end = output.find(b"\n", position)
        if end < 0:
            raise ValueError("truncated proof blob header")
        header = output[position:end].split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"missing proof blob: {path}")
        size = int(header[2])
        start = end + 1
        payload = output[start : start + size]
        if len(payload) != size or output[start + size : start + size + 1] != b"\n":
            raise ValueError("truncated proof blob")
        blobs[path] = payload.decode()
        position = start + size + 1
    if position != len(output):
        raise ValueError("unexpected proof blob output")
    owners: dict[str, str] = {}
    session_names: set[str] = set()
    session_directories: dict[str, Path] = {}
    for path, content in blobs.items():
        if Path(path).name != "ROOT":
            continue
        for session in parse_sessions(content):
            if session.name in session_names:
                raise ValueError("duplicate registered session")
            session_names.add(session.name)
            session_directories[session.name] = Path(path).parent / session.directory
            for theory in session.theories:
                theory_path = (
                    Path(path).parent / session.directory / (theory + ".thy")
                ).as_posix()
                if theory_path in owners or theory_path not in blobs:
                    raise ValueError("ambiguous or missing registered theory")
                owners[theory_path] = session.name
    theories: dict[str, tuple[str, tuple[str, ...]]] = {}
    resources: dict[str, set[str]] = {}
    inventory_set = set(paths)
    proof_root = Path("/") / _ROOT
    for path, content in blobs.items():
        if not path.endswith(".thy"):
            continue
        theory, imports = parse_theory_header(content, Path(path))
        if theory in theories or theory != Path(path).stem:
            raise ValueError("ambiguous theory identity")
        theories[theory] = (path, imports)
        for ref in ml_file_references(content, Path(path)):
            target = Path(os.path.normpath(str(Path(path).parent / ref)))
            if target.is_absolute() or not target.is_relative_to(_ROOT):
                raise ValueError("ML_file target escapes proof root")
            if target.as_posix() not in inventory_set:
                raise ValueError("missing ML_file target")
            check_isabelle_resource_owner(
                proof_root, Path("/") / path, Path("/") / target
            )
            resources.setdefault(target.as_posix(), set()).add(path)
    owners = session_local_import_owners(owners, theories, session_directories)
    return ProofSnapshot(
        owners,
        theories,
        {p: frozenset(v) for p, v in resources.items()},
        frozenset(session_names),
    )


def resource_owners(snapshot: ProofSnapshot, path: str) -> set[str]:
    references = snapshot.resources.get(path, frozenset())
    if not references or any(theory not in snapshot.owners for theory in references):
        raise ValueError(f"unregistered or unreferenced ML_file: {path}")
    return {snapshot.owners[theory] for theory in references}


def deleted_blank_spans(
    before: bytes, after: bytes
) -> tuple[tuple[int, int], ...] | None:
    """Find exact whole blank-line deletions; reject any other byte change."""
    old = before.splitlines(keepends=True)
    new = after.splitlines(keepends=True)
    cursor = 0
    offset = 0
    deleted: list[tuple[int, int]] = []
    for line in old:
        end = offset + len(line)
        if cursor < len(new) and line == new[cursor]:
            cursor += 1
        elif line.strip(b" \t\r\n"):
            return None
        else:
            deleted.append((offset, end))
        offset = end
    return tuple(deleted) if cursor == len(new) and deleted else None


def exterior_blank_deletions(
    root: Path, changes: dict[str, tuple[bytes, bytes, tuple[tuple[int, int], ...]]]
) -> frozenset[str]:
    """Authenticate candidate deletions with the existing native outer lexer."""
    pairs = tuple(
        item
        for before, after, _ in changes.values()
        for item in ((before, "outer"), (after, "outer"))
    )
    lexed = lex_batch(root, DEFAULT_ISABELLE, pairs)
    accepted: set[str] = set()
    for i, (path, (before, _, spans)) in enumerate(changes.items()):
        old_mask, old_key = lexed[2 * i]
        _, new_key = lexed[2 * i + 1]
        if (
            len(old_mask) == len(before)
            and old_key == new_key
            and all(set(old_mask[start:end]) <= {ord("S")} for start, end in spans)
        ):
            accepted.add(path)
    return frozenset(accepted)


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
    registrations: dict[str, tuple[bytes, bytes]] = {}
    candidates: dict[str, tuple[bytes, bytes, tuple[tuple[int, int], ...]]] = {}
    for index in range(0, len(rows), 2):
        status, raw = rows[index : index + 2]
        path = os.fsdecode(raw)
        if status == b"M" and Path(path).name in {"ROOT", "ROOTS"}:
            old_bytes = _git(root, "show", f"{base}:{path}")
            new_bytes = _git(root, "show", f"{candidate}:{path}")
            registrations[path] = (old_bytes, new_bytes)
            spans = deleted_blank_spans(old_bytes, new_bytes)
            if spans is not None:
                candidates[path] = (old_bytes, new_bytes, spans)
    formatting: frozenset[str] = (
        exterior_blank_deletions(root, candidates) if candidates else frozenset()
    )
    owners: set[str] = set()
    retired: set[str] = set()
    before_snapshot: ProofSnapshot | None = None
    after_snapshot: ProofSnapshot | None = None

    def snapshots() -> tuple[ProofSnapshot, ProofSnapshot]:
        nonlocal before_snapshot, after_snapshot
        if before_snapshot is None or after_snapshot is None:
            before_snapshot = git_proof_snapshot(root, base)
            after_snapshot = git_proof_snapshot(root, candidate)
        return before_snapshot, after_snapshot

    for index in range(0, len(rows), 2):
        status, raw = rows[index : index + 2]
        path = os.fsdecode(raw)
        if status not in (b"A", b"M", b"D"):
            raise ValueError(f"unsupported Isabelle source change: {path}")
        if path in formatting:
            continue
        if path.endswith(".thy"):
            if status == b"D":
                old_snapshot, new_snapshot = snapshots()
                old_owner = old_snapshot.owners.get(path)
                if old_owner is None:
                    raise ValueError(f"unregistered theory owner: {path}")
                old_name = Path(path).stem
                if old_name not in new_snapshot.theories and any(
                    Path(name.split(".")[-1]).name == old_name
                    for _, imports in new_snapshot.theories.values()
                    for name in imports
                ):
                    raise ValueError(f"dangling removed theory import: {path}")
                if old_owner in new_snapshot.sessions:
                    owners.add(old_owner)
                else:
                    retired.add(old_owner)
            elif path in paths:
                owners.add(paths[path])
            else:
                old_snapshot, new_snapshot = snapshots()
                owner = new_snapshot.owners.get(path)
                if owner is None:
                    raise ValueError(f"unregistered changed theory: {path}")
                if status == b"M":
                    name = Path(path).stem
                    if (
                        old_snapshot.owners.get(path) != owner
                        or old_snapshot.theories.get(name, (None, ()))[1]
                        != new_snapshot.theories.get(name, (None, ()))[1]
                    ):
                        raise ValueError(f"changed imported theory dependency: {path}")
                owners.add(owner)
        elif Path(path).suffix.lower() in {".ml", ".sml"}:
            old_snapshot, new_snapshot = snapshots()
            ml_owners: set[str] = set()
            if status != b"A":
                ml_owners.update(resource_owners(old_snapshot, path))
            if status != b"D":
                ml_owners.update(resource_owners(new_snapshot, path))
            retired.update(ml_owners - new_snapshot.sessions)
            owners.update(ml_owners & new_snapshot.sessions)
        elif Path(path).name == "ROOT":
            if status == b"D":
                raise ValueError("retired ROOT requires explicit lint scope")
            if status == b"A":
                old_bytes, new_bytes = b"", _git(root, "show", f"{candidate}:{path}")
            else:
                old_bytes, new_bytes = registrations[path]
            old, new = root_blocks(old_bytes.decode()), root_blocks(new_bytes.decode())
            removed = set(old) - set(new)
            retired.update(removed)
            changed = {name for name, block in new.items() if old.get(name) != block}
            if not (changed or removed) or not changed <= sessions.keys():
                raise ValueError("ambiguous ROOT edit")
            owners.update(changed)
        else:
            raise ValueError(f"unsupported Isabelle source change: {path}")
    if retired:
        before_tree, after_tree = snapshots()
        if frozenset(retired) != before_tree.sessions - after_tree.sessions:
            raise ValueError("incomplete session retirement")
        if any(
            retired.intersection((item.parent, *item.dependencies)) for item in declared
        ):
            raise ValueError("retired session still required")
        replaced: set[str] = set()
        for name, (path, _) in before_tree.theories.items():
            if before_tree.owners.get(path) not in retired:
                continue
            if name in after_tree.theories:
                new_path = after_tree.theories[name][0]
                if new_path not in after_tree.owners:
                    raise ValueError("retired session left an unowned theory")
                owners.add(after_tree.owners[new_path])
                replaced.add(before_tree.owners[path])
        for _, imports in after_tree.theories.values():
            if any(name.partition(".")[0] in retired for name in imports):
                raise ValueError("retired session still imported")
        if replaced != retired:
            raise ValueError("each retired session needs a surviving theory owner")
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
    snapshot = git_proof_snapshot(root, candidate)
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
            {
                f"{name}.{Path(path).stem}"
                for path, owner in snapshot.owners.items()
                if owner == name
            },
            (directory / "lint.log").read_text(),
            0,
        )
