"""Ratchet new Isabelle whitespace debt using the installed native lexer."""

from __future__ import annotations

import argparse
import difflib
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from devtools.paths import repository_root
from devtools.runs import run_reported

LEXER = Path("devtools/verification/isabelle_format/lexer.ML")
DEFAULT_ISABELLE = (
    shutil.which("isabelle") or "/Applications/Isabelle2026.app/bin/isabelle"
)


def lex_batch(
    root: Path, isabelle: str, inputs: tuple[tuple[bytes, str], ...]
) -> tuple[tuple[bytes, bytes], ...]:
    """Use one Pure process; refuse errors, missing output or non-roundtrips."""
    if not inputs:
        return ()
    with tempfile.TemporaryDirectory(prefix="isabelle-format-") as directory:
        scratch = Path(directory)
        jobs: list[str] = []
        for index, (content, mode) in enumerate(inputs):
            if mode not in ("outer", "ml"):
                raise ValueError("unsupported Isabelle source language")
            (scratch / f"{index}.input").write_bytes(content)
            jobs.append(f"{index} {mode}")
        (scratch / "jobs").write_text("\n".join(jobs) + "\n", encoding="ascii")
        env = dict(os.environ, NC_ISABELLE_FORMAT_BATCH=str(scratch))
        subprocess.run(
            (isabelle, "ML_process", "-l", "Pure", "-f", str(root / LEXER)),
            cwd=root,
            env=env,
            check=True,
            capture_output=True,
            timeout=60,
        )
        result = tuple(
            (
                (scratch / f"{index}.mask").read_bytes(),
                (scratch / f"{index}.key").read_bytes(),
            )
            for index in range(len(inputs))
        )
        if any(
            len(mask) != len(content)
            for (content, _), (mask, _) in zip(inputs, result, strict=True)
        ):
            raise ValueError("lexer returned a mismatched source mask")
        return result


def whitespace_debt(content: bytes, mask: bytes) -> set[tuple[int, str]]:
    """Identify debt only in lexical whitespace, not comments or literals."""
    if len(content) != len(mask) or set(mask) - {ord("S"), ord("P")}:
        raise ValueError("invalid native lexer mask")
    debt: set[tuple[int, str]] = set()
    previous_blank = False
    offset = 0
    for index, line in enumerate(content.splitlines(keepends=True)):
        end = offset + len(line)
        line_mask = mask[offset:end]
        body = line.rstrip(b"\r\n")
        suffix = len(body.rstrip(b" \t"))
        if suffix < len(body) and all(
            c == ord("S") for c in line_mask[suffix : len(body)]
        ):
            debt.add((index, "trailing whitespace"))
        blank = not body.strip(b" \t") and all(c == ord("S") for c in line_mask)
        if blank and previous_blank:
            debt.add((index, "extra blank line"))
        previous_blank = blank
        offset = end
    return debt


def introduced_debt(
    before: bytes, after: bytes, old_mask: bytes, new_mask: bytes
) -> tuple[tuple[int, str], ...]:
    """Grandfather only unchanged lines that already had the same debt."""
    old_lines = before.splitlines(keepends=True)
    new_lines = after.splitlines(keepends=True)
    old_debt = whitespace_debt(before, old_mask)
    new_debt = whitespace_debt(after, new_mask)
    mapping: dict[int, int] = {}
    for old, new, count in difflib.SequenceMatcher(
        None, old_lines, new_lines, autojunk=False
    ).get_matching_blocks():
        for offset in range(count):
            mapping[new + offset] = old + offset
    return tuple(
        sorted(
            (line + 1, kind)
            for line, kind in new_debt
            if (mapping.get(line, -1), kind) not in old_debt
        )
    )


def _git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(("git", *args), cwd=root)


def changed_sources(root: Path, base: str) -> tuple[tuple[str, bytes, bytes, str], ...]:
    """Read current proof files and their exact base blobs, including renames."""
    _git(root, "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}")
    raw = _git(
        root,
        "diff",
        "--name-status",
        "-z",
        "--find-renames",
        base,
        "--",
        "proofs/isabelle",
    )
    fields = iter(raw.split(b"\0")[:-1])
    paths: list[tuple[str | None, str]] = []
    for status in fields:
        code = status.decode("ascii")
        old = os.fsdecode(next(fields))
        if code.startswith("R"):
            paths.append((old, os.fsdecode(next(fields))))
        elif code != "D":
            paths.append((None if code == "A" else old, old))
    untracked = _git(
        root,
        "ls-files",
        "--others",
        "--exclude-standard",
        "-z",
        "--",
        "proofs/isabelle",
    )
    paths.extend((None, os.fsdecode(p)) for p in untracked.split(b"\0") if p)
    result: list[tuple[str, bytes, bytes, str]] = []
    for previous, name in paths:
        path = root / name
        if path.suffix not in (".thy", ".ML", ".sml") and path.name not in (
            "ROOT",
            "ROOTS",
        ):
            continue
        if (
            path.is_symlink()
            or not path.is_file()
            or not path.resolve().is_relative_to(root)
        ):
            raise ValueError(f"unsafe changed proof path: {name!r}")
        before = b"" if previous is None else _git(root, "show", f"{base}:{previous}")
        result.append(
            (
                name,
                before,
                path.read_bytes(),
                "ml" if path.suffix in (".ML", ".sml") else "outer",
            )
        )
    return tuple(result)


def check_changed(root: Path, base: str, isabelle: str = DEFAULT_ISABELLE) -> int:
    """Reject new whitespace violations before dispatching affected proofs."""
    rows = changed_sources(root, base)
    pairs = tuple(
        item
        for _, before, after, mode in rows
        for item in ((before, mode), (after, mode))
    )
    masks = lex_batch(root, isabelle, pairs)
    failures: list[str] = []
    for index, (name, before, after, _) in enumerate(rows):
        for line, reason in introduced_debt(
            before, after, masks[2 * index][0], masks[2 * index + 1][0]
        ):
            failures.append(f"{name}:{line}: {reason}")
    for failure in failures:
        print(failure)
    print(
        f"Checked {len(rows)} changed Isabelle files; {len(failures)} new whitespace violations"
    )
    return int(bool(failures))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True, help="exact Git base commit")
    parser.add_argument("--isabelle", default=DEFAULT_ISABELLE)
    args = parser.parse_args()
    return check_changed(repository_root(), args.base, args.isabelle)


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
