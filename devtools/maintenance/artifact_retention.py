"""Review and archive inactive results explicitly; ordinary runs never prune output.

Reviewed evidence lives outside the repository. Use compact retirement for
verified generated copies and reserve archives for unique historical material.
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

from devtools.maintenance.process_usage import paths_in_use as active_paths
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


def file_record(root: Path, path: Path) -> FileRecord:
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


def inventory_files(root: Path, unit: Path) -> tuple[FileRecord, ...]:
    pending: list[Path] = [unit]
    records: list[FileRecord] = []
    while pending:
        path = pending.pop()
        record = file_record(root, path)
        records.append(record)
        if record.kind == "directory":
            pending.extend(sorted(path.iterdir(), reverse=True))
    return tuple(sorted(records, key=lambda record: record.path))


def maintained_references(repository: Path) -> set[str]:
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
    if Path(relative).parts[0] in {"wheels", "dist"} or any(
        Path(item.path).suffix in {".whl", ".pyc", ".pyo"}
        or Path(item.path).name in {"pyvenv.cfg", "CMakeCache.txt", "build.ninja"}
        for item in files
    ):
        reasons.add("build output requires separate consumer and recovery review")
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
        if outcome == "running":
            from devtools.checks.run_retention import interrupted_run

            if interrupted_run(results / path, results.parent) is not None:
                outcome = "interrupted"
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

    A build product by itself is never a receipt.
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
            if path.suffix in {
                ".json",
                ".log",
                ".xml",
                ".jsonl",
                ".csv",
                ".txt",
                ".db",
            } and _RECEIPT.search(path.name):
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


def _ignored_results(repository: Path) -> Path:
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
    return results


def inventory(repository: Path) -> Inventory:
    repository = repository.resolve(strict=True)
    results = _ignored_results(repository)
    commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repository, text=True, timeout=30
    ).strip()
    active, references = active_paths(results), maintained_references(repository)
    paths: list[Path] = []
    for path in sorted(results.iterdir()):
        if path.name == "runs" and path.is_dir() and not path.is_symlink():
            paths.extend(sorted(path.iterdir()))
        else:
            paths.append(path)
    raw: list[tuple[str, tuple[FileRecord, ...]]] = []
    for path in paths:
        files = inventory_files(results, path)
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


def _check_run_dependencies(run: Path, source: Path) -> None:
    """Fail closed on unreadable evidence and explicit source dependencies."""
    relative = source.relative_to(run).as_posix()
    token = re.compile(
        r"(?<![A-Za-z0-9_.-])" + re.escape(relative) + r"(?=$|/|[^A-Za-z0-9_.-])"
    )
    named_paths = frozenset(
        {
            "path",
            "file",
            "artifact",
            "receipt",
            "manifest",
            "source_path",
            "source_dir",
            "cwd",
            "working_directory",
        }
    )
    pending = [run]
    while pending:
        directory = pending.pop()
        for path in directory.iterdir():
            if path == source:
                continue
            if path.is_symlink():
                raise ValueError("run evidence contains a symlink")
            if path.is_dir():
                pending.append(path)
                continue
            if (
                not path.is_file()
                or path.stat().st_size > 2 * 1024**2
                or path.suffix
                not in {
                    ".json",
                    ".jsonl",
                    ".log",
                    ".txt",
                    ".xml",
                    ".csv",
                    ".md",
                    ".py",
                    ".sh",
                }
            ):
                raise ValueError("unknown or oversized run evidence")
            try:
                text = path.read_text(encoding="utf-8")
            except (OSError, UnicodeError) as exc:
                raise ValueError("run evidence cannot be inspected") from exc
            if str(source) in text or token.search(text):
                raise ValueError("run evidence references the source copy")
            if path.suffix != ".json":
                continue
            try:
                decoded: object = json.loads(text)
            except ValueError as exc:
                raise ValueError("run JSON evidence is unreadable") from exc
            queue: list[object] = [decoded]
            while queue:
                value = queue.pop()
                mapping = string_keyed_mapping(value)
                if mapping is not None:
                    for key, item in mapping.items():
                        if (
                            (
                                key in named_paths
                                or key.endswith(
                                    (
                                        "_path",
                                        "_file",
                                        "_receipt",
                                        "_manifest",
                                        "_artifact",
                                        "_root",
                                    )
                                )
                            )
                            and isinstance(item, str)
                            and item
                        ):
                            target = Path(item)
                            if not target.is_absolute():
                                target = run / target
                            if not target.exists():
                                raise ValueError("run evidence names a missing path")
                            resolved = target.resolve()
                            if resolved == source or resolved.is_relative_to(source):
                                raise ValueError(
                                    "run evidence depends on the source copy"
                                )
                        queue.append(item)
                elif is_object_list_instance(value):
                    queue.extend(value)


def verify_source_copy(repository: Path, source: Path, commit: str) -> int:
    """Verify an inactive results subtree is exactly a pinned Git source tree.

    This is a classification only. It neither retires the copy nor changes
    the verified archive's requirement to preserve every selected byte.
    """
    repository = repository.resolve(strict=True)
    results = _ignored_results(repository)
    raw_source = Path(os.path.abspath(source))
    for path in (raw_source, *raw_source.parents):
        if path.is_symlink():
            raise ValueError("source copy path contains a symlink")
        if path.resolve() == results:
            break
    else:
        raise ValueError("source copy must be inside results")
    source = raw_source.resolve(strict=True)
    if not source.is_relative_to(results) or source == results:
        raise ValueError("source copy must be inside results")
    relative = source.relative_to(results).as_posix()
    if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", commit):
        raise ValueError("source commit must be a full Git object ID")
    parts = Path(relative).parts
    if len(parts) < 3 or parts[0] != "runs":
        raise ValueError("source copy requires an enclosing run")
    unit = "/".join(parts[:2])
    manifest_path = results / unit / "manifest.json"
    try:
        if manifest_path.is_symlink():
            raise ValueError("run manifest is a symlink")
        run = string_keyed_mapping(json.loads(manifest_path.read_text()))
        before = string_keyed_mapping(run.get("git_source_before")) if run else None
        after = string_keyed_mapping(run.get("git_source_after")) if run else None
    except (OSError, ValueError) as exc:
        raise ValueError("run provenance is unavailable") from exc
    if (
        run is None
        or run.get("outcome") not in {"completed", "passed"}
        or before is None
        or after is None
        or before != after
        or before.get("git_commit") != commit
        or before.get("git_dirty") is not False
    ):
        raise ValueError("run provenance is not clean, completed and pinned")
    if unit in maintained_references(repository):
        raise ValueError("source copy is referenced by maintained source")
    _check_run_dependencies(results / unit, source)
    active = active_paths(results)
    if any(
        not p
        or p == relative
        or p.startswith(relative + "/")
        or relative.startswith(p + "/")
        for p in active
    ):
        raise ValueError("source copy is used by a live process")
    try:
        actual = subprocess.check_output(
            ["git", "rev-parse", "--verify", commit + "^{commit}"],
            cwd=repository,
            text=True,
            timeout=30,
            stderr=subprocess.DEVNULL,
        ).strip()
        if actual != commit:
            raise ValueError("source commit does not resolve exactly")
        fmt = subprocess.check_output(
            ["git", "rev-parse", "--show-object-format"],
            cwd=repository,
            text=True,
            timeout=30,
        ).strip()
        tree_id = subprocess.check_output(
            ["git", "rev-parse", "--verify", commit + "^{tree}"],
            cwd=repository,
            text=True,
            timeout=30,
        ).strip()
        if before.get("git_tree") != tree_id or before.get("git_object_format") != fmt:
            raise ValueError(
                "run tree or object format does not match the pinned commit"
            )
        tree = subprocess.check_output(
            ["git", "ls-tree", "-rz", "--full-tree", commit],
            cwd=repository,
            timeout=30,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise ValueError("source commit evidence is unavailable") from exc
    if fmt not in {"sha1", "sha256"}:
        raise ValueError("unsupported Git object format")
    expected: dict[str, tuple[str, str]] = {}
    expected_dirs: set[str] = set()
    for row in tree.split(b"\0"):
        if not row:
            continue
        header, sep, raw_name = row.partition(b"\t")
        fields = header.split(b" ")
        if (
            not sep
            or len(fields) != 3
            or fields[0] not in {b"100644", b"100755"}
            or fields[1] != b"blob"
        ):
            raise ValueError("source tree contains unsupported entries")
        entry_name = os.fsdecode(raw_name)
        if (
            not entry_name
            or entry_name.startswith("/")
            or any(part in {"", ".", ".."} for part in entry_name.split("/"))
        ):
            raise ValueError("source tree contains an invalid path")
        expected[entry_name] = (fields[0].decode(), fields[2].decode())
        expected_dirs.update(
            parent.as_posix()
            for parent in Path(entry_name).parents
            if parent != Path(".")
        )
    if not expected or not source.is_dir():
        raise ValueError("source copy or pinned tree is empty")
    seen: set[str] = set()
    object_sizes: dict[str, int] = {}
    for path in source.rglob("*"):
        name = path.relative_to(source).as_posix()
        info = path.lstat()
        if stat.S_ISDIR(info.st_mode):
            if name not in expected_dirs:
                raise ValueError("source copy contains an untracked directory")
            continue
        if not stat.S_ISREG(info.st_mode) or name not in expected:
            raise ValueError("source copy contains an untracked or nonregular entry")
        mode, oid = expected[name]
        if bool(info.st_mode & 0o111) != (mode == "100755"):
            raise ValueError("source copy mode differs from Git")
        digest = hashlib.new(fmt)
        digest.update(f"blob {info.st_size}\0".encode())
        with path.open("rb") as stream:
            while chunk := stream.read(1024**2):
                digest.update(chunk)
        checked_info = path.lstat()
        if (
            checked_info.st_dev,
            checked_info.st_ino,
            checked_info.st_size,
            checked_info.st_mtime_ns,
            checked_info.st_ctime_ns,
            checked_info.st_mode,
        ) != (
            info.st_dev,
            info.st_ino,
            info.st_size,
            info.st_mtime_ns,
            info.st_ctime_ns,
            info.st_mode,
        ) or digest.hexdigest() != oid:
            raise ValueError(
                "source copy differs from Git or changed during verification"
            )
        seen.add(name)
        object_sizes[oid] = info.st_size
    if seen != set(expected):
        raise ValueError("source copy is incomplete")
    try:
        object_lines = subprocess.check_output(
            ["git", "cat-file", "--batch-check"],
            cwd=repository,
            text=True,
            input="".join(oid + "\n" for oid in object_sizes),
            timeout=30,
        ).splitlines()
    except (OSError, subprocess.SubprocessError) as exc:
        raise ValueError("Git source objects are unavailable") from exc
    if object_lines != [f"{oid} blob {size}" for oid, size in object_sizes.items()]:
        raise ValueError("missing Git object or wrong blob size")
    return len(seen)


def compact_source_copy(
    repository: Path, source: Path, commit: str, manifest: Path
) -> dict[str, object]:
    """Retire only an exact Git source copy after a durable, rechecked pin."""
    repository = repository.resolve(strict=True)
    results = repository / "results"
    count = verify_source_copy(repository, source, commit)
    source = source.resolve(strict=True)
    records = inventory_files(results, source)
    target = external_destination(repository, manifest)
    pin = "refs/retention/source/" + commit
    payload: dict[str, object] = {
        "schema": 1,
        "kind": "git-source-copy",
        "repository": str(repository),
        "commit": commit,
        "pin": pin,
        "source": source.relative_to(results).as_posix(),
        "files": [asdict(record) for record in records],
    }
    data = (json.dumps(payload, indent=2) + "\n").encode()
    with target.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    if target.read_bytes() != data:
        raise ValueError("source copy manifest verification failed")
    directory_fd = os.open(target.parent, os.O_RDONLY)
    try:
        os.fsync(directory_fd)
    finally:
        os.close(directory_fd)
    old = subprocess.run(
        ["git", "rev-parse", "--verify", pin],
        cwd=repository,
        text=True,
        capture_output=True,
        timeout=30,
        check=False,
    )
    if old.returncode == 0 and old.stdout.strip() != commit:
        raise ValueError("existing source pin names a different object")
    if old.returncode not in {0, 128}:
        raise ValueError("source pin cannot be inspected")
    subprocess.run(
        ["git", "update-ref", pin, commit, commit if old.returncode == 0 else ""],
        cwd=repository,
        check=True,
        timeout=30,
    )
    pinned = subprocess.check_output(
        ["git", "rev-parse", "--verify", pin + "^{commit}"],
        cwd=repository,
        text=True,
        timeout=30,
    ).strip()
    if (
        pinned != commit
        or verify_source_copy(repository, source, commit) != count
        or inventory_files(results, source) != records
    ):
        raise ValueError("source copy changed or pin failed; nothing removed")
    for record in sorted(
        records, key=lambda item: len(Path(item.path).parts), reverse=True
    ):
        path = results / record.path
        if any(
            parent.is_symlink()
            for parent in path.parents
            if parent.is_relative_to(results)
        ):
            raise ValueError("source copy parent became a symlink")
        if record.kind == "directory":
            path.rmdir()
        else:
            if file_record(results, path) != record:
                raise ValueError(
                    "source copy changed during retirement; reconstruct from pinned Git"
                )
            path.unlink()
    return {
        "mode": "compact-source-copy",
        "commit": commit,
        "pin": pin,
        "manifest": str(target),
        "files": count,
    }


def _plain(value: Inventory) -> object:
    return json.loads(json.dumps(asdict(value)))


def external_destination(repository: Path, path: Path) -> Path:
    path = path.resolve()
    if path == repository or repository in path.parents:
        raise ValueError("plans and archives must be outside the repository")
    if path.exists():
        raise ValueError(f"destination already exists: {path}")
    return path


def reserve_completion(completion_path: Path) -> int:
    completion_fd = os.open(
        completion_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o400
    )
    try:
        os.fsync(completion_fd)
        directory_fd = os.open(completion_path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory_fd)
        finally:
            os.close(directory_fd)
        return completion_fd
    except BaseException:
        os.close(completion_fd)
        raise


def write_completion(completion_fd: int, result: dict[str, object]) -> None:
    with os.fdopen(completion_fd, "wb", closefd=False) as stream:
        stream.write((json.dumps(result, sort_keys=True, indent=2) + "\n").encode())
        stream.flush()
        os.fsync(stream.fileno())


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
    archive_path = external_destination(root, archive_path)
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
            if file_record(results, results / record.path) != record:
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
                if file_record(results, path) != record:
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
    mode.add_argument(
        "--verify-source-copy", type=Path, help="classify an exact Git source copy"
    )
    mode.add_argument(
        "--compact-source-copy",
        type=Path,
        help="retire an exact pinned Git source copy",
    )
    parser.add_argument(
        "--manifest", type=Path, help="new external compact retention manifest"
    )
    parser.add_argument(
        "--source-commit", help="full Git commit ID for source-copy verification"
    )
    parser.add_argument(
        "--archive", type=Path, help="new .tar.gz archive outside the repository"
    )
    options = parser.parse_args()
    root = repository_root()
    if options.compact_source_copy:
        if not options.source_commit or not options.manifest or options.archive:
            parser.error(
                "--compact-source-copy requires --source-commit and --manifest"
            )
        print(
            json.dumps(
                compact_source_copy(
                    root,
                    options.compact_source_copy,
                    options.source_commit,
                    options.manifest,
                )
            )
        )
    elif options.verify_source_copy:
        if not options.source_commit or options.archive or options.manifest:
            parser.error("--verify-source-copy requires --source-commit and no archive")
        count = verify_source_copy(
            root, options.verify_source_copy, options.source_commit
        )
        print(
            json.dumps(
                {
                    "mode": "verified-source-copy",
                    "commit": options.source_commit,
                    "files": count,
                }
            )
        )
    elif options.source_commit or options.manifest:
        parser.error("source-copy options require a source-copy mode")
    elif options.plan:
        if options.archive:
            parser.error("--archive requires --apply")
        destination = external_destination(root, options.plan)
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
