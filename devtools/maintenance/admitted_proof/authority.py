"""Check the operator's immutable source selection before loading NC tools."""

from __future__ import annotations

import hashlib
import json
import os
import re
import stat
import subprocess
from pathlib import Path
from typing import Any, cast

BOUND = {"timeout": 680, "session_timeout": 300, "threads": 4}
KEYS = ("source", "tree", "pin", "base", "sessions")


def unique(entries: list[tuple[str, Any]]) -> dict[str, Any]:
    result = dict(entries)
    if len(entries) != len(result):
        raise ValueError("duplicate field")
    return result


def absolute(text: str) -> Path:
    path = Path(text)
    if not path.is_absolute() or path.resolve(strict=True) != path:
        raise ValueError("path must be absolute and canonical")
    return path


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(
        ("git", "--no-replace-objects", "-C", str(root), *args), timeout=30
    )


def authorize(request: dict[str, Any], validate: bool) -> str:
    fields = {*KEYS, *BOUND, "root", "scratch"}
    if validate:
        fields.add("receipt")
    if set(request) != fields or any(
        type(request[k]) is not int or request[k] != v for k, v in BOUND.items()
    ):
        raise ValueError("unexpected request or resource limits")
    selected = {k: request[k] for k in KEYS}
    sessions = cast(list[str], selected["sessions"])
    if (
        type(selected["sessions"]) is not list
        or not sessions
        or any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", s) for s in sessions)
        or len(set(sessions)) != len(sessions)
        or any(not re.fullmatch("[0-9a-f]{40}", selected[k]) for k in KEYS[:-1])
    ):
        raise ValueError("invalid session or source identity")
    authority = absolute(os.environ["NC_PROOF_AUTHORITY"])
    info = authority.stat()
    if (
        not stat.S_ISREG(info.st_mode)
        or info.st_uid not in {0, os.geteuid()}
        or info.st_mode & 0o222
    ):
        raise ValueError("expected read-only operator authority")
    policies = json.loads(authority.read_bytes(), object_pairs_hook=unique)
    drivers = [
        row["devtools"]
        for row in policies
        if row == {**selected, "devtools": row["devtools"]}
    ]
    if len(drivers) != 1 or not re.fullmatch("[0-9a-f]{40}", drivers[0]):
        raise ValueError("no unique approved job")
    return str(drivers[0])


def inventory(root: Path, pin: str | None, *, results: bool) -> None:
    """Hash actual bytes, including files that Git's index might skip."""
    extras = git(root, "ls-files", "-z", "--others").split(b"\0")
    if any(p and not (results and p.startswith(b"results/")) for p in extras):
        raise ValueError("unexpected checkout content")
    if git(root, "status", "--porcelain", "--ignore-submodules=none"):
        raise ValueError("dirty checkout")
    for record in git(root, "ls-tree", "-rz", "--full-tree", "HEAD").split(b"\0"):
        if not record:
            continue
        header, path = record.split(b"\t", 1)
        mode, kind, oid = header.split()
        if pin and path == b"verified_tooling":
            if header != f"160000 commit {pin}".encode():
                raise ValueError("wrong gitlink")
            continue
        item = root / os.fsdecode(path)
        info = item.lstat()
        expected = b"100755" if info.st_mode & 0o111 else b"100644"
        if (
            kind != b"blob"
            or mode != expected
            or not stat.S_ISREG(info.st_mode)
            or item.resolve(strict=True) != item
        ):
            raise ValueError("invalid tracked file")
        digest = hashlib.sha1(f"blob {info.st_size}\0".encode(), usedforsecurity=False)
        with item.open("rb") as stream:
            for block in iter(lambda: stream.read(131072), b""):
                digest.update(block)
        if digest.hexdigest().encode() != oid:
            raise ValueError("worktree bytes differ from pinned Git object")


def authenticate(
    root: Path, request: dict[str, Any], driver: str, *, results: bool
) -> None:
    identities = (
        git(
            root,
            "rev-parse",
            "HEAD",
            "HEAD^{tree}",
            "HEAD:verified_tooling",
            "HEAD:devtools",
        )
        .decode()
        .splitlines()
    )
    if identities != [request[k] for k in KEYS[:3]] + [driver]:
        raise ValueError("wrong source, pin or driver")
    git(root, "merge-base", "--is-ancestor", request["base"], "HEAD")
    nested = absolute(str(root / "verified_tooling"))
    if git(nested, "rev-parse", "HEAD").decode().strip() != request["pin"]:
        raise ValueError("wrong tooling checkout")
    inventory(nested, None, results=False)
    inventory(root, request["pin"], results=results)
