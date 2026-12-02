"""Review and archive inactive results explicitly; ordinary runs never prune output.

The archive and reviewed inventory must live outside the repository. Every
retired byte is verified in the archive before any source file is removed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import tarfile
from dataclasses import asdict, dataclass
from pathlib import Path

from devtools.paths import repository_root
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)

SCHEMA = 1
PROTECTED_ROOTS = frozenset(
    {
        "current",
        "release",
        "releases",
        "isabelle",
        "exports",
        "certificates",
        "wheels",
        "dist",
    }
)
_REFERENCE = re.compile(r"results/([A-Za-z0-9_./-]+)")
_RECEIPT = re.compile(r"receipt|certificate|export|isabelle|wheel|release", re.I)
_PROOF_SELECTORS = frozenset({"--suite", "--session", "--comma-stage"})


@dataclass(frozen=True)
class FileRecord:
    path: str
    kind: str
    bytes: int
    allocated_bytes: int
    digest: str
    mode: int
    uid: int
    gid: int
    modified_ns: int
    inode: int


@dataclass(frozen=True)
class Unit:
    path: str
    keep: tuple[str, ...]
    files: tuple[FileRecord, ...]


@dataclass(frozen=True)
class Inventory:
    schema: int
    repository: str
    commit: str
    units: tuple[Unit, ...]


def _record(root: Path, path: Path) -> FileRecord:
    info = path.lstat()
    if stat.S_ISLNK(info.st_mode):
        kind, digest = (
            "link",
            hashlib.sha256(os.fsencode(os.readlink(path))).hexdigest(),
        )
    elif stat.S_ISREG(info.st_mode):
        kind = "file"
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
    elif stat.S_ISDIR(info.st_mode):
        kind, digest = "directory", ""
    else:
        raise ValueError(f"special file requires manual retention: {path}")
    return FileRecord(
        path.relative_to(root).as_posix(),
        kind,
        info.st_size if kind != "directory" else 0,
        info.st_blocks * 512 if kind != "directory" else 0,
        digest,
        info.st_mode,
        info.st_uid,
        info.st_gid,
        info.st_mtime_ns,
        info.st_ino,
    )


def _files(root: Path, unit: Path) -> tuple[FileRecord, ...]:
    pending: list[Path] = [unit]
    records: list[FileRecord] = []
    while pending:
        path = pending.pop()
        record = _record(root, path)
        records.append(record)
        if record.kind == "directory":
            pending.extend(sorted(path.iterdir(), reverse=True))
    return tuple(sorted(records, key=lambda record: record.path))


def active_paths(results: Path) -> tuple[str, ...]:
    """Check local command lines and open paths on macOS and Linux, fail closed."""
    commands = subprocess.check_output(
        ["ps", "-axo", "pid=,command="], text=True, timeout=30
    )
    opened = subprocess.run(
        ["lsof", "-nP", "-a", "-u", str(os.getuid()), "-Fpn"],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    if opened.returncode != 0 or opened.stderr.strip():
        raise ValueError("could not reliably inspect open local files")
    paths: set[str] = set()
    prefix = str(results) + "/"
    for line in opened.stdout.splitlines():
        if line.startswith("n" + prefix):
            paths.add(line[1 + len(prefix) :])
        elif line == "n" + str(results):
            paths.add("")
    for line in commands.splitlines():
        if line.split(maxsplit=1)[0] == str(os.getpid()):
            continue
        for match in _REFERENCE.finditer(line):
            paths.add(match.group(1).rstrip("/"))
    return tuple(sorted(paths))


def _references(repository: Path) -> set[str]:
    names = subprocess.check_output(
        ["git", "ls-files", "-z"], cwd=repository, timeout=30
    )
    paths: set[str] = set()
    for name in names.rstrip(b"\0").split(b"\0"):
        if not name:
            continue
        path = repository / os.fsdecode(name)
        if path.suffix not in {".py", ".md", ".toml", ".sh", ".json"}:
            continue
        if path.is_symlink() or path.stat().st_size > 2 * 1024**2:
            continue
        for match in _REFERENCE.finditer(path.read_text(encoding="utf-8")):
            parts = Path(match.group(1)).parts
            if parts and ".." not in parts:
                paths.add("/".join(parts[:2] if parts[0] == "runs" else parts[:1]))
    return paths


def _keep(
    results: Path,
    relative: str,
    files: tuple[FileRecord, ...],
    commit: str,
    references: set[str],
    active: tuple[str, ...],
    receipts: set[str],
) -> tuple[str, ...]:
    reasons: set[str] = set()
    if Path(relative).parts[0] in PROTECTED_ROOTS:
        reasons.add("protected evidence root")
    if relative in references:
        reasons.add("referenced by maintained source or documentation")
    if relative in receipts:
        reasons.add("latest release, proof, export or wheel evidence")
    if any(
        not p
        or p == relative
        or p.startswith(relative + "/")
        or relative.startswith(p + "/")
        for p in active
    ):
        reasons.add("referenced by a live process")
    for record in files:
        path = Path(record.path)
        if path.name != "manifest.json":
            continue
        if record.kind != "file":
            reasons.add("active or unreadable manifest")
            continue
        try:
            manifest = string_keyed_mapping(json.loads((results / path).read_text()))
        except (OSError, ValueError):
            manifest = None
        outcome = manifest.get("outcome") if manifest is not None else None
        if (
            manifest is None
            or not isinstance(outcome, str)
            or outcome in {"", "running"}
        ):
            reasons.add("active or unreadable manifest")
            continue
        for field in ("git_source_before", "git_source_after"):
            source = string_keyed_mapping(manifest.get(field))
            if source is not None and source.get("git_commit") == commit:
                reasons.add("current source provenance")
    return tuple(sorted(reasons))


def _latest_receipts(
    results: Path, units: list[tuple[str, tuple[FileRecord, ...]]]
) -> set[str]:
    """Keep the newest copy of each evidence filename and proof command class.

    Older receipts are still preserved byte-for-byte in the verified archive.
    Explicit source/document references and current-source runs are additional
    unconditional keeps, independent of this supersession rule.
    """
    latest: dict[str, tuple[int, str]] = {}
    for relative, files in units:
        successful = False
        top_manifest = next(
            (
                record
                for record in files
                if record.path == relative + "/manifest.json" and record.kind == "file"
            ),
            None,
        )
        if top_manifest is not None:
            try:
                top = string_keyed_mapping(
                    json.loads((results / top_manifest.path).read_text())
                )
                successful = top is not None and top.get("outcome") in (
                    "completed",
                    "passed",
                )
            except (OSError, ValueError):
                pass
        for record in files:
            path = Path(record.path)
            keys: list[str] = []
            if path.suffix == ".whl" or (
                path.suffix
                in {".json", ".log", ".xml", ".jsonl", ".csv", ".txt", ".db"}
                and _RECEIPT.search(path.name)
            ):
                keys.append("receipt:" + path.name)
            if path.name == "manifest.json" and record.kind == "file":
                try:
                    manifest = string_keyed_mapping(
                        json.loads((results / path).read_text())
                    )
                except (OSError, ValueError):
                    manifest = None
                command = manifest.get("command") if manifest else None
                if is_object_list_instance(command):
                    words = [part for part in command if isinstance(part, str)]
                    if any(
                        re.search(r"isabelle|wheel|export", part, re.I)
                        or part in {"proofs", "all", "p0"}
                        or part.partition("=")[0] in {"--comma-stage", "--session"}
                        or part in {"--suite=proofs", "--suite=all", "--suite=p0"}
                        for part in words
                    ):
                        module = (
                            words[words.index("-m") + 1]
                            if "-m" in words and words.index("-m") + 1 < len(words)
                            else Path(words[0]).name
                        )
                        selectors: list[str] = []
                        for index, part in enumerate(words):
                            flag, equals, value = part.partition("=")
                            if flag in _PROOF_SELECTORS:
                                if equals:
                                    selectors.append(value)
                                elif index + 1 < len(words):
                                    selectors.append(words[index + 1])
                        keys.append("command:" + ":".join([module, *selectors]))
            for key in keys:
                candidate = (record.modified_ns, relative)
                for category in (key, key + ":successful") if successful else (key,):
                    if candidate > latest.get(category, (-1, "")):
                        latest[category] = candidate
    return {relative for _, relative in latest.values()}


def inventory(repository: Path) -> Inventory:
    repository = repository.resolve(strict=True)
    results = repository / "results"
    if results.is_symlink() or not results.is_dir():
        raise ValueError("results must be a real directory")
    tracked = subprocess.check_output(
        ["git", "ls-files", "--", "results"], cwd=repository, timeout=30
    )
    ignored = subprocess.run(
        ["git", "check-ignore", "-q", "results/"],
        cwd=repository,
        timeout=30,
        check=False,
    )
    if tracked or ignored.returncode != 0:
        raise ValueError("retention requires wholly ignored, untracked results")
    commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repository, text=True, timeout=30
    ).strip()
    active, references = active_paths(results), _references(repository)
    paths: list[Path] = []
    for path in sorted(results.iterdir()):
        if path.name == "runs" and path.is_dir() and not path.is_symlink():
            paths.extend(sorted(path.iterdir()))
        else:
            paths.append(path)
    raw: list[tuple[str, tuple[FileRecord, ...]]] = []
    for path in paths:
        files = _files(results, path)
        relative = path.relative_to(results).as_posix()
        raw.append((relative, files))
    receipts = _latest_receipts(results, raw)
    units = tuple(
        Unit(
            relative,
            _keep(results, relative, files, commit, references, active, receipts),
            files,
        )
        for relative, files in raw
    )
    return Inventory(SCHEMA, str(repository), commit, units)


def _plain(value: Inventory) -> object:
    return json.loads(json.dumps(asdict(value)))


def _outside(repository: Path, path: Path) -> Path:
    path = path.resolve()
    if path == repository or repository in path.parents:
        raise ValueError("plans and archives must be outside the repository")
    if path.exists():
        raise ValueError(f"destination already exists: {path}")
    return path


def verify_archive(archive_path: Path, records: tuple[FileRecord, ...]) -> None:
    expected = {record.path: record for record in records}
    with tarfile.open(archive_path, "r|gz") as archive:
        for member in archive:
            record = expected.pop(member.name.rstrip("/"), None)
            if record is None:
                raise ValueError("archive contains an unexpected or duplicate member")
            if member.mode != stat.S_IMODE(record.mode):
                raise ValueError("archive permissions changed")
            if (member.uid, member.gid) != (record.uid, record.gid):
                raise ValueError("archive ownership metadata changed")
            if record.kind == "file" and member.isfile():
                stream = archive.extractfile(member)
                if stream is None:
                    raise ValueError("archive member has no payload")
                checksum = hashlib.sha256()
                with stream:
                    while chunk := stream.read(1024**2):
                        checksum.update(chunk)
                if member.size != record.bytes or checksum.hexdigest() != record.digest:
                    raise ValueError("archive payload verification failed")
            elif record.kind == "link" and member.issym():
                if (
                    hashlib.sha256(os.fsencode(member.linkname)).hexdigest()
                    != record.digest
                ):
                    raise ValueError("archive link verification failed")
            elif not (record.kind == "directory" and member.isdir()):
                raise ValueError("archive member type changed")
    if expected:
        raise ValueError("archive is incomplete")


def apply_plan(repository: Path, plan: object, archive_path: Path) -> dict[str, int]:
    current = inventory(repository)
    if plan != _plain(current):
        raise ValueError(
            "inventory or keep rules changed; create and review a new plan"
        )
    root = Path(current.repository)
    archive_path = _outside(root, archive_path)
    checksum_path = archive_path.with_suffix(archive_path.suffix + ".sha256")
    if checksum_path.exists() or checksum_path.is_symlink():
        raise ValueError("archive checksum destination already exists")
    results = root / "results"
    candidates = tuple(unit for unit in current.units if not unit.keep)
    records = tuple(record for unit in candidates for record in unit.files)
    with tarfile.open(
        archive_path, "x:gz", compresslevel=3, dereference=False
    ) as archive:
        for record in records:
            if _record(results, results / record.path) != record:
                raise ValueError("artifact changed before archiving")
            # Explicit members keep symlinks as links and store each regular
            # payload independently, including hard links, using public APIs.
            member = tarfile.TarInfo(record.path)
            member.mode = stat.S_IMODE(record.mode)
            member.uid, member.gid = record.uid, record.gid
            member.mtime = record.modified_ns / 10**9
            if record.kind == "file":
                member.size = record.bytes
                with (results / record.path).open("rb") as stream:
                    archive.addfile(member, stream)
            else:
                member.type = (
                    tarfile.DIRTYPE if record.kind == "directory" else tarfile.SYMTYPE
                )
                if record.kind == "link":
                    member.linkname = os.readlink(results / record.path)
                archive.addfile(member)
    verify_archive(archive_path, records)
    with archive_path.open("rb") as stream:
        os.fsync(stream.fileno())
        archive_digest = hashlib.file_digest(stream, "sha256").hexdigest()
    with checksum_path.open("x") as stream:
        stream.write(archive_digest + "  " + archive_path.name + "\n")
        stream.flush()
        os.fsync(stream.fileno())
    # Recheck content, live processes, manifests and immutable rules after the
    # potentially long archive operation, before retiring even the first file.
    if plan != _plain(inventory(root)):
        raise ValueError(
            "artifacts became active or changed; archive kept, nothing removed"
        )
    for unit in candidates:
        for record in sorted(
            unit.files, key=lambda item: len(Path(item.path).parts), reverse=True
        ):
            path = results / record.path
            # A swapped parent symlink must never redirect removal outside results.
            if any(
                parent.is_symlink()
                for parent in path.parents
                if parent.is_relative_to(results)
            ):
                raise ValueError("artifact parent became a symlink")
            if record.kind == "directory":
                path.rmdir()
            else:
                if _record(results, path) != record:
                    raise ValueError(
                        "artifact changed during removal; recover from archive"
                    )
                path.unlink()
    return {
        "retired_units": len(candidates),
        "retired_files": sum(record.kind != "directory" for record in records),
        "retired_bytes": sum(record.bytes for record in records),
        "archive_bytes": archive_path.stat().st_size,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--plan", type=Path, help="write a dry-run inventory outside the repository"
    )
    mode.add_argument(
        "--apply", type=Path, help="apply an unchanged, reviewed inventory"
    )
    parser.add_argument(
        "--archive", type=Path, help="new .tar.gz archive outside the repository"
    )
    options = parser.parse_args()
    root = repository_root()
    if options.plan:
        if options.archive:
            parser.error("--archive requires --apply")
        destination = _outside(root, options.plan)
        snapshot = inventory(root)
        with destination.open("x") as stream:
            json.dump(asdict(snapshot), stream, indent=2)
            stream.write("\n")
        print(
            json.dumps(
                {
                    "mode": "dry-run",
                    "plan": str(destination),
                    "keep_units": sum(bool(unit.keep) for unit in snapshot.units),
                    "archive_units": sum(not unit.keep for unit in snapshot.units),
                    "archive_bytes": sum(
                        record.bytes
                        for unit in snapshot.units
                        if not unit.keep
                        for record in unit.files
                    ),
                },
                indent=2,
            )
        )
    else:
        if not options.archive:
            parser.error("--apply requires --archive")
        plan_path = options.apply.resolve()
        if root == plan_path or root in plan_path.parents:
            parser.error("reviewed plan must be outside the repository")
        summary = apply_plan(root, json.loads(plan_path.read_text()), options.archive)
        print(json.dumps({"mode": "apply", **summary}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
