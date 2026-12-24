"""Run a main landing stage only after verifying its incoming commit range."""

import os
import sys
from pathlib import Path
from subprocess import SubprocessError

from devtools.maintenance.commit_policy import MAIN, batch, git

SCOPES = ("docs", "proof", "runtime", "tooling", "release")


def preflight(scope: str, base: str, candidate: str) -> None:
    if scope not in SCOPES:
        raise ValueError("unknown landing scope")
    if Path(git("rev-parse", "--show-toplevel").decode()) != Path.cwd():
        raise ValueError("run at the repository root")
    if git("rev-parse", "HEAD").decode() != candidate or git("status", "--porcelain"):
        raise ValueError("require the clean exact candidate")
    remote = git("ls-remote", "--exit-code", "--refs", "origin", MAIN).split()
    if remote != [base.encode(), MAIN.encode()]:
        raise ValueError("origin/main changed or absent")
    batch(base, candidate)
    print(f"commit-policy verified {scope} {base}..{candidate}", flush=True)


def main() -> None:
    if len(sys.argv) < 6 or sys.argv[4] != "--":
        sys.exit("expected SCOPE BASE_SHA CANDIDATE_SHA -- COMMAND [ARGS...]")
    try:
        preflight(sys.argv[1], sys.argv[2], sys.argv[3])
        os.execvp(sys.argv[5], sys.argv[5:])
    except (OSError, ValueError, SubprocessError) as error:
        sys.exit(f"main landing refused: {error}")


if __name__ == "__main__":
    main()
