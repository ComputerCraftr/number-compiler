#!/usr/bin/env python3
"""Number Compiler landing adapter for the pinned shared hooks."""

import os
import subprocess
import sys
from pathlib import Path

if __name__ == "__main__" and not __package__:
    if Path.cwd() != Path(__file__).resolve().parents[2]:
        sys.exit("invoke the commit policy from the repository root")
    os.execv(
        sys.executable,
        [
            sys.executable,
            "-B",
            "-m",
            "devtools.maintenance.commit_policy",
            *sys.argv[1:],
        ],
    )

from verified_tooling.git_support import commit_policy as policy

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
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(str(exc))
