#!/usr/bin/env python3
"""Number Compiler commit policy. Run directly or install as shared Git hooks."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SUBJECT = re.compile(
    rb"(?:feat|fix|perf|refactor|test|docs|build|ci|chore)"
    rb"(?:\([a-zA-Z0-9][a-zA-Z0-9._/-]*\))?!?: \S[^\r\n]*"
)
MAIN = "refs/heads/main"


def git(*args: str, repo: Path | None = None) -> bytes:
    return subprocess.check_output(
        ["git", "--no-replace-objects", *args], cwd=repo, timeout=30
    ).strip()


def subject(message: bytes, label: str) -> None:
    line = message.partition(b"\n")[0].removesuffix(b"\r")
    if not SUBJECT.fullmatch(line) or b"\0" in line:
        raise ValueError(
            f"{label}: expected type(scope): description or type: description"
        )


def batch(old: str, new: str, repo: Path | None = None) -> None:
    """Validate the exact remote tip and proposed tip without rechecking old debt."""

    def read(*args: str) -> bytes:
        return git(*args, repo=repo)

    for oid in (old, new):
        if not re.fullmatch(r"(?:[a-f0-9]{40}|[a-f0-9]{64})", oid) or not oid.strip(
            "0"
        ):
            raise ValueError(
                "require existing base and proposed tip, no creation or deletion"
            )
        if read("rev-parse", "--verify", oid + "^{commit}").decode() != oid:
            raise ValueError("expected full commit object ID")
    if read("rev-parse", "--is-shallow-repository") != b"false":
        raise ValueError("complete history required")
    if read("merge-base", old, new).decode() != old:
        raise ValueError("non-fast-forward update")
    for row in read(
        "rev-list", "--reverse", "--parents", old + ".." + new
    ).splitlines():
        commit, *parents = row.decode().split()
        if len(parents) != 1:
            raise ValueError(f"{commit}: merge or extra root in landing")
        raw = read("cat-file", "commit", commit)
        subject(raw.partition(b"\n\n")[2], commit)


def push() -> None:
    for row in sys.stdin:
        _, new, ref, old = row.split()
        if ref == MAIN:
            batch(old, new)


def install() -> None:
    directory = Path(
        git("rev-parse", "--path-format=absolute", "--git-common-dir").decode()
    )
    hooks = directory / "hooks"
    if hooks.is_symlink() or git(
        "rev-parse", "--path-format=absolute", "--git-path", "hooks"
    ).decode() != str(hooks):
        raise ValueError("resolve custom hooks path before installation")
    hooks.mkdir(exist_ok=True)
    targets = [hooks / name for name in ("commit-msg", "pre-push")]
    data = Path(__file__).read_bytes()
    for target in targets:
        if target.is_symlink() or (target.exists() and target.read_bytes() != data):
            raise ValueError(f"review existing hook first: {target}")
    for target in targets:
        if not target.exists():
            with tempfile.NamedTemporaryFile(dir=hooks, delete=False) as handle:
                handle.write(data)
                tmp = Path(handle.name)
            try:
                tmp.chmod(0o755)
                os.link(tmp, target)
            finally:
                tmp.unlink()
        if not os.access(target, os.X_OK) or target.read_bytes() != data:
            raise ValueError(f"hook installation failed: {target}")
        print(target)


def main() -> None:
    name = Path(sys.argv[0]).name
    if name == "commit-msg":
        subject(Path(sys.argv[1]).read_bytes(), "commit")
    elif name == "pre-push":
        push()
    elif sys.argv[1:] == ["install"]:
        install()
    elif len(sys.argv) == 4 and sys.argv[1] == "check":
        batch(sys.argv[2], sys.argv[3])
    else:
        raise ValueError("use install or check OLD_SHA NEW_SHA")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, IndexError, subprocess.SubprocessError) as error:
        sys.exit(f"commit policy refused: {error}")
