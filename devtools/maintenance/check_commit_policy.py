#!/usr/bin/env python3
"""Exercise the installed Git policy in a disposable clone and local bare remote."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path


def exercise(tmp: Path) -> None:
    script = Path(__file__).with_name("commit_policy.py").resolve()
    source_repo = script.parents[2]
    repo = tmp / "repo"
    remote = tmp / "remote.git"
    linked = tmp / "linked"
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(
        GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_TERMINAL_PROMPT="0"
    )

    def run(*args: str, cwd: Path = repo, refused: str = "") -> str:
        result = subprocess.run(
            args, cwd=cwd, env=env, capture_output=True, text=True, timeout=20
        )
        if refused:
            if not result.returncode or refused not in result.stderr:
                raise AssertionError((args, result.returncode, result.stderr))
            print("refused", refused)
        elif result.returncode:
            raise AssertionError((args, result.stderr))
        return result.stdout.strip()

    run("git", "init", "-b", "main", str(repo), cwd=tmp)
    run("git", "init", "--bare", "-b", "main", str(remote), cwd=tmp)
    run("git", "config", "user.name", "Hook test")
    run("git", "config", "user.email", "hook@example.invalid")
    run("git", "remote", "add", "origin", str(remote))
    (repo / "tracked.txt").write_text("clean\n")
    run("git", "add", "tracked.txt")
    commit = ("git", "commit", "--allow-empty", "-m")
    push = ("git", "push", "origin")
    run(*commit, "Historical subject")
    run(*commit, "Historical subject")
    run(*push, "main")
    old = run("git", "rev-parse", "HEAD")
    hooks = repo / ".git" / "hooks"
    donor = source_repo / "verified_tooling"

    def checkout_tooling(where: Path) -> None:
        run(
            "git",
            "clone",
            "--quiet",
            "--no-local",
            str(donor),
            "verified_tooling",
            cwd=where,
        )
        run(
            "git",
            "-C",
            "verified_tooling",
            "checkout",
            "--detach",
            run("git", "rev-parse", "HEAD", cwd=donor),
            cwd=where,
        )

    (repo / ".git/info/exclude").write_text("/verified_tooling/\n")
    checkout_tooling(repo)
    run(sys.executable, str(script), "install")
    installed = {
        name: (hooks / name).read_bytes() for name in ("commit-msg", "pre-push")
    }
    run("git", "worktree", "add", "--detach", str(linked), old)
    checkout_tooling(linked)
    run("git", "switch", "-c", "landing-fixture", cwd=linked)
    run(sys.executable, str(script), "install", cwd=linked)
    for invalid in (
        "No prefix",
        "fake: unregistered",
        "fix(): blank",
        "feat:  ",
        "Fix: uppercase",
        "fixup! fix: old subject",
        "squash! fix: old subject",
    ):
        run(*commit, invalid, refused="expected a Conventional Commit")
    run(*commit, "oops", cwd=linked, refused="expected a Conventional Commit")
    run(*commit, "fix(api)!: preserve the boundary", cwd=linked)
    run("git", "commit", "--amend", "--no-edit", "--allow-empty", cwd=linked)
    first = run("git", "rev-parse", "HEAD", cwd=linked)
    run(*commit, "docs: record the guard", cwd=linked)
    new = run("git", "rev-parse", "HEAD", cwd=linked)
    check = (sys.executable, str(script), "check")
    # The landing command runs in a clone without relying on installed hooks.
    source = script.parents[2]
    probe = tmp / "stage-started"
    env["PYTHONPATH"] = os.pathsep.join((str(source), str(source / "src")))
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    def stage(
        scope: str, base: str, candidate: str, where: Path, refused: str = ""
    ) -> None:
        probe.unlink(missing_ok=True)
        env.update(
            GIT_CONFIG_COUNT="1",
            GIT_CONFIG_KEY_0="core.hooksPath",
            GIT_CONFIG_VALUE_0=os.devnull,
        )
        run(
            sys.executable,
            "-m",
            "devtools.checks.release",
            "landing",
            scope,
            base,
            candidate,
            "--",
            sys.executable,
            "-c",
            "import pathlib,sys; pathlib.Path(sys.argv[1]).touch()",
            str(probe),
            cwd=where,
            refused=refused,
        )
        del env["GIT_CONFIG_COUNT"], env["GIT_CONFIG_KEY_0"], env["GIT_CONFIG_VALUE_0"]
        if probe.exists() != (not refused):
            raise AssertionError("unexpected landing stage invocation")

    for scope in ("docs", "proof", "runtime", "tooling", "release"):
        stage(scope, old, new, linked)
    (linked / "untracked.txt").write_text("dirty\n")
    stage("proof", old, new, linked, "dirty")
    (linked / "untracked.txt").unlink()
    (linked / "tracked.txt").write_text("changed\n")
    stage("proof", old, new, linked, "dirty")
    run("git", "checkout", "--", "tracked.txt", cwd=linked)
    stage("proof", old, first, linked, "changed")
    run("git", "switch", "--detach", cwd=linked)
    stage("proof", old, new, linked, "main landing refused")
    stage("release", old, new, linked)
    run("git", "switch", "landing-fixture", cwd=linked)
    with tempfile.TemporaryDirectory(prefix="landing-volatile-") as volatile:
        clone = Path(volatile) / "clone"
        run("git", "clone", "-q", "--no-local", str(remote), str(clone), cwd=tmp)
        stage("proof", old, old, clone, "temporary")
    print("verified all five main landing scopes")
    if "--proof-format" in sys.argv:
        lexer = Path("devtools/verification/isabelle_format/lexer.ML")
        proof = linked / "proofs/isabelle/Example.thy"
        env.pop("NUMBER_COMPILER_ISABELLE_LINT_RECEIPTS", None)
        for gap, refusal in (
            ("\n\n", "missing mandatory Isabelle lint"),
            ("\n\n\n", "new Isabelle whitespace"),
        ):
            (linked / lexer).parent.mkdir(parents=True, exist_ok=True)
            (linked / lexer).write_bytes((source / lexer).read_bytes())
            proof.parent.mkdir(parents=True, exist_ok=True)
            proof.write_text(f"theory Example imports Main begin{gap}end\n")
            registry = proof.with_name("ROOT")
            registry.write_text("session Example = HOL +\n  theories Example\n")
            run("git", "add", str(lexer), str(proof), str(registry), cwd=linked)
            run(*commit, "test(proofs): check whitespace", cwd=linked)
            tip = run("git", "rev-parse", "HEAD", cwd=linked)
            stage("proof", old, tip, linked, refusal)
            run("git", "reset", "--hard", new, cwd=linked)
    run(*check, old, new)
    run(*push, "HEAD:main", cwd=linked)
    # Each rejection exercises the real pre-push hook and the actual Stage 0
    # entry with hooks disabled; historical debt remains outside the range.
    run(*commit, "docs: record the guard", cwd=linked)
    adjacent = run("git", "rev-parse", "HEAD", cwd=linked)
    stage(
        "proof", new, adjacent, linked, f"{adjacent[:12]} duplicates previous subject"
    )
    run(
        *push,
        "HEAD:main",
        cwd=linked,
        refused=f"{adjacent[:12]} duplicates previous subject",
    )
    run("git", "reset", "--hard", new, cwd=linked)
    run(*commit, "fix: repeated subject", "--no-verify", cwd=linked)
    run(*commit, "fix: repeated subject", "--no-verify", cwd=linked)
    duplicate_last = run("git", "rev-parse", "HEAD", cwd=linked)
    stage(
        "proof",
        new,
        duplicate_last,
        linked,
        f"{duplicate_last[:12]} duplicates previous subject",
    )
    run(
        *push,
        "HEAD:main",
        cwd=linked,
        refused=f"{duplicate_last[:12]} duplicates previous subject",
    )
    run("git", "reset", "--hard", new, cwd=linked)
    run(*commit, "fix: repeated subject", cwd=linked)
    run(*commit, "test: intervening subject", cwd=linked)
    run(*commit, "fix: repeated subject", cwd=linked)
    nonadjacent = run("git", "rev-parse", "HEAD", cwd=linked)
    stage("proof", new, nonadjacent, linked)
    run(*check, new, nonadjacent)
    run("git", "reset", "--hard", new, cwd=linked)
    run(
        "git",
        "commit",
        "--allow-empty",
        "--cleanup=verbatim",
        "-m",
        "fix: exact bytes ",
        cwd=linked,
    )
    run(
        "git",
        "commit",
        "--allow-empty",
        "--cleanup=verbatim",
        "-m",
        "fix: exact bytes",
        cwd=linked,
    )
    distinct_bytes = run("git", "rev-parse", "HEAD", cwd=linked)
    stage("proof", new, distinct_bytes, linked)
    run(*check, new, distinct_bytes)
    run("git", "reset", "--hard", new, cwd=linked)
    print("verified duplicate boundary, in-batch, nonadjacent and exact subject bytes")
    run(*commit, "bad bypass", "--no-verify", cwd=linked)
    bad = run("git", "rev-parse", "HEAD", cwd=linked)[:12]
    run(*commit, "test: cover a buried bad commit", cwd=linked)
    tip = run("git", "rev-parse", "HEAD", cwd=linked)
    stage("release", new, tip, linked, bad)
    # Exercise the original submission CLI with hooks bypassed. Missing inputs
    # would fail later, so require the actual invalid intermediate commit ID.
    env["PYTHONPATH"] = os.pathsep.join((str(source), str(source / "src")))

    def direct(where: Path, expected: str) -> None:
        run(
            sys.executable,
            "-m",
            "devtools.checks.release",
            "detached",
            "submit",
            "--timings",
            "absent-plan",
            "--lock",
            "absent-lock",
            cwd=where,
            refused=expected,
        )

    direct(linked, bad)
    direct(repo, "invalid, reversed or oversized range")
    print("verified direct release rejection before scheduling")
    stage("proof", old, tip, linked, "origin/main changed")
    run(*check, new, tip, refused=bad)
    run(*push, "HEAD:main", cwd=linked, refused=bad)
    run(*push, ":main", refused="expected full nonzero commit")
    run(*push, "+" + first + ":main", refused="invalid, reversed or oversized range")
    stage("docs", new, old, repo, "invalid, reversed or oversized range")
    run(*commit, "fix: unrelated change")
    run("git", "merge", "--no-ff", "-m", "chore: merge two tips", new)
    stage(
        "runtime",
        new,
        run("git", "rev-parse", "HEAD"),
        repo,
        "expected one direct parent",
    )
    direct(repo, "expected one direct parent")
    run(*push, "main", refused="expected one direct parent")
    run(*push, "main:refs/heads/dev")
    dev = run("git", "rev-parse", "HEAD")
    run(
        "git",
        "push",
        "--force-with-lease=refs/heads/dev:" + dev,
        "origin",
        first + ":refs/heads/dev",
    )
    if run("git", "rev-parse", "dev", cwd=remote) != first:
        raise AssertionError("coordinated development update failed")
    print("verified development merge and force-with-lease")
    if run("git", "rev-parse", "main", cwd=remote) != new:
        raise AssertionError("remote main moved on rejection")
    for name in ("commit-msg", "pre-push"):
        target = hooks / name
        target.write_bytes(b"unreviewed hook\n")
        run(sys.executable, str(script), "install", refused="preserve existing hook")
        target.unlink()
        target.symlink_to(script)
        run(sys.executable, str(script), "install", refused="preserve existing hook")
        target.unlink()
        target.write_bytes(installed[name])
        target.chmod(0o755)
    print(
        "verified linked hooks, linear batch, old-history boundary and unchanged rejected tip"
    )


if __name__ == "__main__":
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="landing-policy-", dir=parent) as scratch:
        exercise(Path(scratch))
