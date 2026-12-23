"""Discover possible original Python shards. Only the lane verifier grants reuse."""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path

from devtools.checks.durable_receipts import read_validated_scratch
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping


def archive_only_change(repository: Path, old: str, new: str) -> bool:
    """Permit only existing regular archived prose. Reject additions and renames."""
    return _prose_change(repository, old, new, sprints=False)


def document_change(repository: Path, old: str, new: str) -> bool:
    """Require a fresh docs, catalog and policy check for sprint edits."""
    return _prose_change(repository, old, new, sprints=True)


def _prose_change(repository: Path, old: str, new: str, *, sprints: bool) -> bool:
    if not all(re.fullmatch(r"(?:[0-9a-f]{40}|[0-9a-f]{64})", c) for c in (old, new)):
        raise ValueError("invalid revision")
    rows = subprocess.check_output(
        (
            "git",
            "--no-replace-objects",
            "-C",
            str(repository),
            "diff-tree",
            "-r",
            "--raw",
            "--no-commit-id",
            "--no-renames",
            "--no-ext-diff",
            "--no-abbrev",
            "-z",
            old,
            new,
        ),
        timeout=10,
    ).split(b"\0")
    if rows.pop() or not rows or len(rows) % 2:
        return False
    for meta, path in zip(rows[::2], rows[1::2], strict=True):
        if sprints:
            edit = meta.startswith(b":100644 100644 ") and meta.endswith(b" M")
            addition = meta.startswith(b":000000 100644 ") and meta.endswith(b" A")
            if edit and path in {
                b"docs/development.md",
                b"docs/index.md",
                b"docs/catalog.toml",
            }:
                continue
            if (edit or addition) and re.fullmatch(
                rb"docs/sprints/week-of-[0-9]{4}-[0-9]{2}-[0-9]{2}/[a-zA-Z0-9_-]+\.md",
                path,
            ):
                continue
        if (
            not meta.startswith(b":100644 100644 ")
            or not meta.endswith(b" M")
            or not re.fullmatch(rb"docs/archive/[a-zA-Z0-9_/-]+\.md", path)
        ):
            return False
    return True


def original_candidate(repository: Path) -> tuple[Path, ...]:
    """Select at most one prior original. Treat directory entries only as hints."""
    from devtools.checks.release_lane_evidence import origin_store, run_store
    from devtools.checks.shard_reuse_inputs import same_committed_tree

    try:
        origins = origin_store(repository, create=False)
    except FileNotFoundError:
        return ()
    root = run_store(repository)
    for path in sorted(
        origins.glob("detached-*-evidence.json"),
        key=lambda p: p.lstat().st_mtime_ns,
        reverse=True,
    ):
        if not re.fullmatch(r"detached-[0-9a-f]{32}-evidence\.json", path.name):
            continue
        try:
            raw, _ = read_validated_scratch(path, 8 * 1024**2)
            record = string_keyed_mapping(json.loads(raw))
            if (
                record is None
                or record.get("lane") != "python"
                or record.get("run_directory") != path.stem
            ):
                continue
            source = string_keyed_mapping(record.get("source"))
            old = source.get("git_commit") if source else None
            if not isinstance(old, str) or not same_committed_tree(repository, old):
                continue
            prior = root / path.stem
            if prior.is_symlink() or (prior / "bounded").is_symlink():
                continue
            data, _ = read_validated_scratch(
                prior / "bounded/release-seal.json", 8 * 1024**2
            )
            seal = string_keyed_mapping(json.loads(data))
            if (
                seal
                and seal.get("shard_inputs_schema") == 1
                and seal.get("reuse_edges") == []
            ):
                return (prior,)
        except (ValueError, OSError, subprocess.SubprocessError):
            continue
    return ()
