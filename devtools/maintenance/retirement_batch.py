"""Resumable, locked retirement of authenticated historical output groups."""

from __future__ import annotations

import fcntl
import hashlib
import json
import os
import stat
import subprocess
import tempfile
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

from devtools.maintenance.process_usage import paths_in_use


def write_batch_record(path: Path, data: dict[str, Any]) -> None:
    with tempfile.NamedTemporaryFile(dir=path.parent, mode="w", delete=False) as f:
        temp = Path(f.name)
        json.dump(data, f, sort_keys=True)
        f.flush()
        os.fsync(f.fileno())
    temp.replace(path)
    sync_directory(path.parent)


def sync_directory(parent: Path) -> None:
    fd = os.open(parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _identity(i: os.stat_result) -> list[int]:
    return [
        i.st_dev,
        i.st_ino,
        i.st_uid,
        i.st_mode,
        i.st_nlink,
        i.st_size,
        i.st_mtime_ns,
        i.st_ctime_ns,
        i.st_blocks * 512,
    ]


def _visit(path: Path, sha: str, expected: list[int] | None = None) -> list[int]:
    if path.parent.resolve(strict=True) != path.parent:
        raise ValueError("linked parent")
    directory = os.open(path.parent, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY)
    try:
        i = os.stat(path.name, dir_fd=directory, follow_symlinks=False)
        if (
            not stat.S_ISREG(i.st_mode)
            or i.st_uid != os.getuid()
            or i.st_nlink != 1
            or i.st_size > 128 * 1024**2
        ):
            raise ValueError("unsafe output")
        row = _identity(i)
        if expected is not None and expected != row:
            raise ValueError("changed output identity")
        with os.fdopen(
            os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=directory), "rb"
        ) as stream:
            if (
                row != _identity(os.fstat(stream.fileno()))
                or hashlib.file_digest(stream, "sha256").hexdigest() != sha
            ):
                raise ValueError("changed output digest")
            if expected is not None:
                if row != _identity(
                    os.stat(path.name, dir_fd=directory, follow_symlinks=False)
                ) or not os.path.samestat(os.fstat(directory), path.parent.lstat()):
                    raise ValueError("replaced output")
                os.unlink(path.name, dir_fd=directory)
        return row
    finally:
        os.close(directory)


def retire(
    scope: Path,
    receipt: Path,
    select: Callable[[Path], tuple[dict[str, Any], dict[Path, str]]],
    groups: list[Path],
    references: Callable[[set[Path]], set[Path]],
    *,
    apply: str | None = None,
    review: dict[str, str] | None = None,
) -> dict[str, Any]:
    """A plan is durable before unlink. Each in-flight group has a synced cursor."""
    if (
        scope.resolve(strict=True) != scope
        or receipt.parent.resolve(strict=True) != receipt.parent
        or receipt.is_relative_to(scope)
    ):
        raise ValueError("invalid scope")
    fd = os.open(scope, os.O_DIRECTORY | os.O_NOFOLLOW | os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return _locked(scope, receipt, select, groups, references, apply, fd, review)
    finally:
        os.close(fd)


Selector = Callable[[Path], tuple[dict[str, Any], dict[Path, str]]]


def _locked(
    scope: Path,
    receipt: Path,
    select: Selector,
    groups: list[Path],
    references: Callable[[set[Path]], set[Path]],
    apply: str | None,
    fd: int,
    review: dict[str, str] | None,
) -> dict[str, Any]:
    plan = receipt.with_suffix(".intent")
    cursor = receipt.with_suffix(".progress")
    if os.path.lexists(receipt):
        raise ValueError("completed sweep")
    if apply is None:
        if os.path.lexists(plan) or os.path.lexists(cursor):
            raise ValueError("pending sweep")
        pending: dict[str, Any] = {}
        held: dict[str, str] = {}
        for group in groups:
            if group.parent != scope or group.resolve(strict=True) != group:
                raise ValueError("invalid group")
            try:
                auth, paths = select(group)
                if not paths or not all(
                    p.is_relative_to(group) and ".." not in p.parts for p in paths
                ):
                    raise ValueError("unsafe targets")
                rows = {str(p): [sha, _visit(p, sha)] for p, sha in paths.items()}
                pending[group.name] = dict(auth=auth, rows=rows)
            except (
                KeyError,
                OSError,
                ValueError,
                TypeError,
                subprocess.CalledProcessError,
            ) as e:
                held[group.name] = str(e)[:180]
        write_batch_record(plan, dict(scope=str(scope), groups=pending, held=held))
    if plan.is_symlink():
        raise ValueError("linked intent")
    raw = plan.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw)
    batches = data["groups"]
    blocked = references(
        {Path(name) for batch in batches.values() for name in batch["rows"]}
    )
    active = paths_in_use(scope, held_directory=(fd, scope))
    if apply is None:
        return dict(
            digest=digest,
            groups=len(batches),
            held=data["held"],
            references=len(blocked),
            active=len(active),
            allocated=sum(
                row[1][-1]
                for batch in batches.values()
                for row in batch["rows"].values()
            ),
        )
    if apply != digest or data["scope"] != str(scope):
        raise ValueError("wrong review")
    index = -1
    if os.path.lexists(cursor):
        if cursor.is_symlink():
            raise ValueError("linked cursor")
        state = json.loads(cursor.read_bytes())
        if state["digest"] != digest or state.get("review") != review:
            raise ValueError("wrong checkpoint")
        index = state["index"]
        data["held"] = state["held"]
    results: dict[str, Any] = {}
    for n, (name, batch) in enumerate(batches.items()):
        if name in data["held"]:
            continue
        group = scope / name
        if group.parent != scope or group.resolve(strict=True) != group:
            raise ValueError("changed scope")
        rows = batch["rows"]
        auth, targets = select(group)
        if auth != batch["auth"] or {str(p): s for p, s in targets.items()} != {
            p: r[0] for p, r in rows.items()
        }:
            raise ValueError("source changed")
        if blocked.intersection(targets) or any(
            not item or Path(item).parts[0] == name for item in active
        ):
            if n <= index:
                raise ValueError("pending group acquired a consumer")
            data["held"][name] = "live or referenced"
            continue
        if n > index:
            for p in targets:
                if not os.path.lexists(p):
                    raise ValueError("missing before retirement")
            write_batch_record(
                cursor, dict(digest=digest, index=n, held=data["held"], review=review)
            )
        for p, sha in targets.items():
            if not p.is_relative_to(group) or ".." in p.parts:
                raise ValueError("outside group")
            if os.path.lexists(p):
                _visit(p, sha, rows[str(p)][1])
        for parent in {p.parent for p in targets}:
            sync_directory(parent)
        if any(os.path.lexists(p) for p in targets):
            raise ValueError("residual output")
        results[name] = auth | dict(
            files=len(rows),
            logical=sum(v[1][5] for v in rows.values()),
            allocated=sum(v[1][-1] for v in rows.values()),
        )
    result = dict(
        schema=1,
        time=time.time(),
        scope=str(scope),
        digest=digest,
        removed=results,
        held=data["held"],
        status="completed",
        valid_acceptance=False,
        files=sum(v["files"] for v in results.values()),
        allocated=sum(v["allocated"] for v in results.values()),
        logical=sum(v["logical"] for v in results.values()),
        residual=0,
        review=review,
    )
    write_batch_record(receipt, result)
    cursor.unlink(missing_ok=True)
    plan.unlink()
    return result
