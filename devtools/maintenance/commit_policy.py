#!/usr/bin/env python3
"""Number Compiler landing adapter for the pinned shared hooks."""

import subprocess
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from verified_tooling import commit_policy as policy

MAIN = "refs/heads/main"


def git(*args: str, repo: Path | None = None) -> bytes:
    return subprocess.check_output(
        ["git", "--no-replace-objects", *args], cwd=repo, timeout=30
    ).strip()


def batch(old: str, new: str, repo: Path | None = None) -> None:
    """Validate only the proposed main range, including the boundary subject."""
    errors = policy.violations(repo or Path.cwd(), old, new)
    if errors:
        raise ValueError("\n".join(errors))


if __name__ == "__main__":
    try:
        policy.main(sys.argv[1:])
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"commit policy refused: {error}")
