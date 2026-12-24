#!/usr/bin/env python3
"""Exercise the installed Git policy in a disposable clone and local bare remote."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path


def exercise(tmp: Path) -> None:
    script = Path(__file__).with_name("commit_policy.py").resolve()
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
    commit = ("git", "commit", "--allow-empty", "-m")
    push = ("git", "push", "origin")
    run(*commit, "Historical subject")
    run(*push, "main")
    old = run("git", "rev-parse", "HEAD")
    run(sys.executable, str(script), "install")
    run("git", "worktree", "add", "--detach", str(linked), old)
    run(sys.executable, str(script), "install", cwd=linked)
    for invalid in (
        "No prefix",
        "fake: unregistered",
        "fix(): blank",
        "feat:  ",
        "Fix: uppercase",
    ):
        run(*commit, invalid, refused="expected type")
    run(*commit, "oops", cwd=linked, refused="expected type")
    run(*commit, "fix(api)!: preserve the boundary", cwd=linked)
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
    print("verified all five main landing scopes")
    run(*check, old, new)
    run(*push, "HEAD:main", cwd=linked)
    run(*commit, "bad bypass", "--no-verify", cwd=linked)
    bad = run("git", "rev-parse", "HEAD", cwd=linked)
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
    direct(repo, "non-fast-forward")
    print("verified direct release rejection before scheduling")
    stage("proof", old, tip, linked, "origin/main changed")
    run(*check, new, tip, refused=bad)
    run(*push, "HEAD:main", cwd=linked, refused=bad)
    run(*push, ":main", refused="no creation or deletion")
    run(*push, "+" + first + ":main", refused="non-fast-forward")
    stage("docs", new, old, repo, "non-fast-forward")
    run(*commit, "fix: unrelated change")
    run("git", "merge", "--no-ff", "-m", "chore: merge two tips", new)
    stage("runtime", new, run("git", "rev-parse", "HEAD"), repo, "merge or extra root")
    direct(repo, "merge or extra root")
    run(*push, "main", refused="merge or extra root")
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
    print(
        "verified linked hooks, linear batch, old-history boundary and unchanged rejected tip"
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        exercise(Path(scratch))
