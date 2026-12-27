"""Inventory or remove reproducible Python bytecode from a completed local run.

Run directories and their logs, wheels, certificates and proof artifacts stay
in place. Deletion is opt-in and only removes bytecode with its source present.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
import re
import stat
import struct
import subprocess
import sys
from dataclasses import asdict, dataclass
from datetime import datetime
from pathlib import Path

from devtools.maintenance import process_usage
from devtools.paths import repository_root
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping

_BYTECODE = re.compile(r"(.+)\.cpython-[0-9]+(?:\.opt-[012])?\.pyc\Z")


@dataclass(frozen=True, slots=True)
class BytecodeCandidate:
    path: str
    source: str
    bytes: int
    inode: int
    modified_ns: int


def _matches_source(bytecode: Path, source: Path) -> bool:
    """Keep orphaned, foreign-version and stale compiled code as evidence."""
    try:
        with bytecode.open("rb") as stream:
            header = stream.read(16)
        if len(header) != 16 or header[:4] != importlib.util.MAGIC_NUMBER:
            return False
        flags = struct.unpack("<I", header[4:8])[0]
        if flags == 0:
            timestamp, size = struct.unpack("<II", header[8:])
            stat = source.stat()
            return bool(
                timestamp == int(stat.st_mtime) & 0xFFFFFFFF
                and size == stat.st_size & 0xFFFFFFFF
            )
        if flags in (1, 3):
            return bool(header[8:] == importlib.util.source_hash(source.read_bytes()))
    except OSError:
        return False
    return False


def _prior_boot(path: Path, started: str) -> bool:
    """Legacy local macOS runs require a reboot after creation and last write."""
    if sys.platform != "darwin":
        return False
    raw = subprocess.check_output(
        ["sysctl", "-n", "kern.boottime"], text=True, timeout=3
    )
    found = re.search(r"sec\s*=\s*(\d+),", raw)
    if not found:
        return False
    boot = int(found[1])
    return (
        max(
            datetime.fromisoformat(started).timestamp(),
            *(
                stamp
                for item in (path, path.parent)
                for stamp in (
                    item.stat().st_mtime,
                    getattr(item.stat(), "st_birthtime", float("inf")),
                )
            ),
        )
        < boot
    )


def interrupted_run(path: Path, repository: Path) -> dict[str, object] | None:
    """Classify an interrupted local owner while preserving the original receipt."""
    run = path.parent
    if (
        path.name != "manifest.json"
        or run.parent != repository / "results/runs"
        or not re.fullmatch(r"\d{8}T\d{6}Z-[0-9a-f]{32}", run.name)
        or path.is_symlink()
        or path.resolve() != path
        or not path.is_file()
    ):
        return None
    try:
        payload = path.read_bytes()
        row = string_keyed_mapping(json.loads(payload))
        if (
            not row
            or row.get("source_root") != str(repository)
            or row.get("outcome") != "running"
            or row.get("evidence_mode") != "development"
            or row.get("durable_receipts", False) is not False
            or any(
                row.get(key) is not False
                for key in ("acceptance_verified", "cacheable", "reusable")
            )
        ):
            return None
        source = string_keyed_mapping(row.get("git_source_before"))
        started = row.get("started_at")
        if (
            not source
            or not isinstance(started, str)
            or datetime.fromisoformat(started).tzinfo is None
        ):
            return None
        commit = source.get("git_commit")
        if not isinstance(commit, str) or not re.fullmatch(
            r"[a-f0-9]{40}|[a-f0-9]{64}", commit
        ):
            return None
        tree = subprocess.check_output(
            ["git", "rev-parse", "--verify", commit + "^{tree}"],
            cwd=repository,
            text=True,
            timeout=5,
            stderr=subprocess.DEVNULL,
        ).strip()
        if tree != source.get("git_tree"):
            return None
        fd = os.open(run, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            if "run_owner" in row:
                from devtools.checks.process_guard import process_snapshot

                owner = string_keyed_mapping(row["run_owner"])
                if (
                    not owner
                    or owner.get("inode") != os.fstat(fd).st_ino
                    or owner.get("run") != run.name
                ):
                    return None
                pid = owner.get("pid")
                if (
                    type(pid) is not int
                    or pid < 1
                    or not isinstance(owner.get("start"), str)
                    or not owner["start"]
                ):
                    return None
                snapshot = process_snapshot()
                if os.getpid() not in snapshot or pid in snapshot:
                    return None
                reason = "owner gone and directory lease released"
            elif _prior_boot(path, started):
                reason = "local creation and last manifest write precede boot"
            else:
                return None
            if path.read_bytes() != payload or run.stat().st_ino != os.fstat(fd).st_ino:
                return None
            return dict(
                outcome="interrupted",
                reason=reason,
                original_outcome="running",
                manifest_sha256=hashlib.sha256(payload).hexdigest(),
                acceptance_verified=False,
            )
        finally:
            os.close(fd)
    except (ValueError, OSError, OverflowError, subprocess.SubprocessError):
        return None


def _running_manifest(path: Path, run: Path) -> bool:
    for directory in (path, *path.parents):
        if directory == run.parent:
            break
        manifest = directory / "manifest.json"
        if manifest.is_symlink():
            return True
        if manifest.is_file():
            try:
                record = string_keyed_mapping(
                    json.loads(manifest.read_text(encoding="utf-8"))
                )
            except (OSError, ValueError):
                return True
            outcome = record.get("outcome") if record is not None else None
            if (
                outcome == "running"
                and directory == run
                and interrupted_run(manifest, run.parent.parent.parent) is not None
            ):
                continue
            if not isinstance(outcome, str) or outcome in {"", "running"}:
                return True
    return False


def bytecode_candidates(run: Path) -> tuple[BytecodeCandidate, ...]:
    """List bytecode files with a regular source and no active run ancestor."""
    if run.is_symlink() or not run.is_dir():
        raise ValueError("run must be a real directory")
    run = run.resolve(strict=True)
    candidates: list[BytecodeCandidate] = []
    for current, directories, files in os.walk(run, followlinks=False):
        directory = Path(current)
        directories[:] = [
            name for name in directories if not (directory / name).is_symlink()
        ]
        if directory.name != "__pycache__" or _running_manifest(directory, run):
            continue
        for name in files:
            match = _BYTECODE.fullmatch(name)
            if match is None:
                continue
            source = directory.parent / (match.group(1) + ".py")
            bytecode = directory / name
            info = bytecode.lstat()
            if (
                not stat.S_ISREG(info.st_mode)
                or source.is_symlink()
                or not source.is_file()
                or not _matches_source(bytecode, source)
            ):
                continue
            candidates.append(
                BytecodeCandidate(
                    str(bytecode.relative_to(run)),
                    str(source.relative_to(run)),
                    info.st_size,
                    info.st_ino,
                    info.st_mtime_ns,
                )
            )
    return tuple(sorted(candidates, key=lambda candidate: candidate.path))


def remove_candidates(run: Path, candidates: tuple[BytecodeCandidate, ...]) -> int:
    """Recheck the entire snapshot before removing any listed bytecode."""
    current = bytecode_candidates(run)
    if current != candidates:
        raise ValueError("bytecode inventory changed; rerun the dry run")
    _require_inactive(run)
    total = 0
    for candidate in candidates:
        path = run / candidate.path
        source = run / candidate.source
        if any(
            parent.is_symlink() for parent in path.parents if parent.is_relative_to(run)
        ):
            raise ValueError("bytecode parent became a symlink")
        info = path.lstat()
        if (
            not stat.S_ISREG(info.st_mode)
            or source.is_symlink()
            or not source.is_file()
            or info.st_ino != candidate.inode
            or info.st_mtime_ns != candidate.modified_ns
            or info.st_size != candidate.bytes
            or not _matches_source(path, source)
            or _running_manifest(path.parent, run)
        ):
            raise ValueError("bytecode changed after the inventory check")
        path.unlink()
        total += candidate.bytes
    return total


def _require_inactive(run: Path) -> None:
    if process_usage.paths_in_use(run):
        raise ValueError("a process still references the run")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", help="one named directory directly under results/runs")
    parser.add_argument("--apply", metavar="PLAN", help="apply a saved dry-run JSON")
    options = parser.parse_args()
    if Path(options.run).name != options.run or options.run in {"", ".", ".."}:
        parser.error("run must be a single directory name")
    root = repository_root() / "results" / "runs"
    run = root / options.run
    candidates = bytecode_candidates(run)
    removed = 0
    if options.apply:
        plan = string_keyed_mapping(
            json.loads(Path(options.apply).read_text(encoding="utf-8"))
        )
        if (
            plan is None
            or plan.get("mode") != "dry-run"
            or plan.get("run") != str(run)
            or plan.get("candidates") != [asdict(candidate) for candidate in candidates]
        ):
            raise ValueError("saved dry-run does not match the current inventory")
        removed = remove_candidates(run, candidates)
    print(
        json.dumps(
            {
                "run": str(run),
                "mode": "apply" if options.apply else "dry-run",
                "candidates": [asdict(candidate) for candidate in candidates],
                "reconciliation": interrupted_run(
                    run / "manifest.json", repository_root()
                ),
                "candidate_bytes": sum(candidate.bytes for candidate in candidates),
                "removed_bytes": removed,
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))
