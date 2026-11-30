"""Identify uncommitted input when a developer uses a worker plan."""

from __future__ import annotations

import hashlib
import os
import subprocess
from pathlib import Path

from devtools.checks.process_guard import remaining_deadline_seconds
from devtools.git_source import GitSource


def dirty_source_digest(root: Path, source: GitSource) -> str | None:
    """Include tracked changes and nonignored new files in development evidence."""
    if not source.dirty:
        return None
    changes = subprocess.check_output(
        ("git", "diff", "--binary", "HEAD", "--"),
        cwd=root,
        timeout=remaining_deadline_seconds(),
    )
    digest = hashlib.sha256()
    digest.update(hashlib.sha256(changes).digest())
    new_files = subprocess.check_output(
        ("git", "ls-files", "--others", "--exclude-standard", "-z"),
        cwd=root,
        timeout=remaining_deadline_seconds(),
    )
    for name in sorted(new_files.rstrip(b"\0").split(b"\0")):
        if not name:
            continue
        path = root / os.fsdecode(name)
        digest.update(name + b"\0")
        if path.is_symlink():
            digest.update(
                b"link" + hashlib.sha256(os.fsencode(os.readlink(path))).digest()
            )
        else:
            with path.open("rb") as stream:
                digest.update(b"file" + hashlib.file_digest(stream, "sha256").digest())
    return digest.hexdigest()
