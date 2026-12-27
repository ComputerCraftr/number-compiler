"""Run a main landing stage only after verifying its incoming commit range."""

import hashlib
import os
import sys
from pathlib import Path
from subprocess import SubprocessError

from devtools.checks.durable_receipts import require_active_handoff
from devtools.maintenance.commit_policy import MAIN, batch, git

SCOPES = ("docs", "proof", "runtime", "tooling", "release")


def landing_identity(
    repo: Path, candidate: str, base: str | None = None
) -> dict[str, str]:
    """Bind the live origin tip and the checked range before any landing work."""
    try:
        if git("rev-parse", "HEAD", repo=repo).decode() != candidate or git(
            "status", "--porcelain", repo=repo
        ):
            raise ValueError("require the clean exact candidate")
        remote = git(
            "ls-remote", "--exit-code", "--refs", "origin", MAIN, repo=repo
        ).split()
        if (
            len(remote) != 2
            or remote[1] != MAIN.encode()
            or (base is not None and remote[0] != base.encode())
        ):
            raise ValueError("origin/main changed or absent")
        old = remote[0].decode()
        batch(old, candidate, repo)
        return dict(
            base=old,
            candidate=candidate,
            policy_sha256=hashlib.sha256(
                (
                    Path(__file__).parents[1] / "maintenance" / "commit_policy.py"
                ).read_bytes()
            ).hexdigest(),
        )
    except (OSError, SubprocessError) as error:
        raise ValueError("cannot verify incoming main history") from error


def preflight(
    scope: str, base: str, candidate: str, command: tuple[str, ...] = ()
) -> None:
    if scope not in SCOPES:
        raise ValueError("unknown landing scope")
    if Path(git("rev-parse", "--show-toplevel").decode()) != Path.cwd():
        raise ValueError("run at the repository root")
    if scope != "release":
        branch = git("symbolic-ref", "-q", "HEAD").decode()
        require_active_handoff(Path.cwd(), Path.cwd(), candidate, branch=branch)
    landing_identity(Path.cwd(), candidate, base)
    if git("diff", "--name-only", base, candidate, "--", "docs", "README.md"):
        from devtools.checks.docs_index import check_docs, check_landing_sizes

        errors = check_docs(Path.cwd())
        if errors:
            raise ValueError("; ".join(errors))
        errors = check_landing_sizes(
            Path.cwd(), base, candidate, os.environ.get("DOCS_STRUCTURAL_REVIEW", "")
        )
        if errors:
            raise ValueError("; ".join(errors))
    if git("diff", "--name-only", base, candidate, "--", "proofs/isabelle"):
        from devtools.checks.isabelle_format_ratchet import check_changed

        if check_changed(Path.cwd(), base):
            raise ValueError("new Isabelle whitespace violations")
        if scope != "release" and command != ("git", "diff", "--check", "origin/main"):
            from devtools.checks.isabelle_lint_landing import require_receipts

            require_receipts(Path.cwd(), base, candidate)
    print(
        f"commit-policy verified {scope} {base}..{candidate}",
        file=sys.stderr,
        flush=True,
    )


def main() -> None:
    if len(sys.argv) < 6 or sys.argv[4] != "--":
        sys.exit("expected SCOPE BASE_SHA CANDIDATE_SHA -- COMMAND [ARGS...]")
    try:
        preflight(sys.argv[1], sys.argv[2], sys.argv[3], tuple(sys.argv[5:]))
        os.execvp(sys.argv[5], sys.argv[5:])
    except (OSError, ValueError, SubprocessError) as error:
        sys.exit(f"main landing refused: {error}")
