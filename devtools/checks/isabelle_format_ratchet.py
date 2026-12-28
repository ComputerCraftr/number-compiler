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
from verified_tooling.git_support.git_snapshot import read_objects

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


def snapshot_git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(("git", "--no-replace-objects", *args), cwd=root)


def changed_sources(root: Path, base: str) -> tuple[tuple[str, bytes, bytes, str], ...]:
    """Read current proof files and their exact base blobs, including renames."""
    resolved = snapshot_git(
        root, "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}"
    )
    base_oid = resolved.decode("ascii").strip()
    if len(base_oid) not in (40, 64) or any(
        c not in "0123456789abcdef" for c in base_oid
    ):
        raise ValueError("invalid base commit identity")
    raw = snapshot_git(
        root,
        "diff",
        "--name-status",
        "-z",
        "--find-renames",
        base_oid,
        "--",
        "proofs/isabelle",
    )
    fields = iter(raw.split(b"\0")[:-1])
    paths: list[tuple[str | None, str]] = []
    try:
        for status in fields:
            code = status.decode("ascii")
            old = os.fsdecode(next(fields))
            if code.startswith("R") and code[1:].isdigit():
                paths.append((old, os.fsdecode(next(fields))))
            elif code in ("A", "M"):
                paths.append((None if code == "A" else old, old))
            elif code != "D":
                raise ValueError(f"unsupported proof change: {code!r}")
    except (StopIteration, UnicodeDecodeError) as error:
        raise ValueError("malformed Git change inventory") from error
    untracked = snapshot_git(
        root,
        "ls-files",
        "--others",
        "--exclude-standard",
        "-z",
        "--",
        "proofs/isabelle",
    )
    paths.extend((None, os.fsdecode(p)) for p in untracked.split(b"\0") if p)
    rows: list[tuple[str | None, str, Path, str]] = []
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
        mode = "ml" if path.suffix in (".ML", ".sml") else "outer"
        rows.append((previous, name, path, mode))
    if not rows:
        return ()
    tree = snapshot_git(
        root, "ls-tree", "-rz", "--full-tree", base_oid, "--", "proofs/isabelle"
    )
    snapshot: dict[str, str] = {}
    for record in tree.split(b"\0"):
        if not record:
            continue
        try:
            header, raw_name = record.split(b"\t", 1)
            tree_mode, kind, oid = header.split(b" ")
        except ValueError as error:
            raise ValueError("malformed Git tree inventory") from error
        name = os.fsdecode(raw_name)
        if name in snapshot:
            raise ValueError("duplicate Git tree path")
        if kind == b"blob" and tree_mode in (b"100644", b"100755"):
            snapshot[name] = oid.decode("ascii")
    old_oids: list[str] = []
    for previous, _, _, _ in rows:
        if previous is not None:
            if previous not in snapshot:
                raise ValueError(f"missing or unsafe base proof path: {previous!r}")
            old_oids.append(snapshot[previous])
    old_values = iter(
        read_objects(
            root,
            old_oids,
            "blob",
            max_object_bytes=16 * 1024 * 1024,
            max_total_bytes=128 * 1024 * 1024,
        )
    )
    return tuple(
        (name, b"" if previous is None else next(old_values), path.read_bytes(), mode)
        for previous, name, path, mode in rows
    )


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
