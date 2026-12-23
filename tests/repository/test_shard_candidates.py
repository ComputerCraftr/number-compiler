"""Only tracked edits to existing archived prose can bypass tree equality."""

import subprocess
from pathlib import Path

import pytest

from devtools.checks.shard_candidates import archive_only_change


def test_archive_projection_fails_closed(tmp_path: Path) -> None:
    def git(*args: str) -> str:
        return subprocess.check_output(
            ("git", "-C", str(tmp_path), *args), text=True, timeout=10
        ).strip()

    def commit() -> str:
        git("add", ".")
        git(
            "-c",
            "user.name=fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "fixture",
        )
        return git("rev-parse", "HEAD")

    git("init", "-q")
    archive = tmp_path / "docs/archive/notes.md"
    archive.parent.mkdir(parents=True)
    archive.write_text("old")
    old = commit()
    archive.write_text("new")
    new = commit()
    assert archive_only_change(tmp_path, old, new)
    for target in (
        "docs/archive/extra.md",
        "src/core.py",
        "devtools/checks/runner.py",
        "proofs/ROOT",
        "tests/test_x.py",
        "pyproject.toml",
    ):
        file = tmp_path / target
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text("changed")
        after = commit()
        assert not archive_only_change(tmp_path, new, after)
        new = after
    with pytest.raises(ValueError):
        archive_only_change(tmp_path, "HEAD", new)
