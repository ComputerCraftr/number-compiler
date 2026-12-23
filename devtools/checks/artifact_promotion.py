"""Promote validated child artifacts through held no-follow descriptors.

The caller supplies the exact artifact inventory after semantic validation;
this module never turns an unvalidated child output into release evidence.
"""

from __future__ import annotations

import hashlib
import os
import stat
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Protocol
from uuid import uuid4

from devtools.checks.durable_receipts import AnchoredRun

_LIMIT = 256 * 1024**2
_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW


class _DirectoryEntries(Protocol):
    def __next__(self) -> os.DirEntry[str]: ...

    def close(self) -> None: ...


@dataclass(frozen=True)
class PromotionEvidence:
    """Runner-owned source and guard facts checked before publication."""

    command: tuple[str, ...]
    source_before: Mapping[str, object]
    source_after: Mapping[str, object]
    outcome: str
    child_returncode: int
    cleanup_confirmed: bool

    def check(self) -> None:
        if (
            not self.command
            or not self.source_before
            or self.source_before != self.source_after
            or self.source_before.get("git_dirty") is not False
            or self.outcome != "completed"
            or self.child_returncode != 0
            or self.cleanup_confirmed is not True
        ):
            raise ValueError("artifact promotion has incomplete guard or source facts")


def _write_snapshot_bytes(fd: int, data: bytes) -> None:
    with os.fdopen(fd, "wb", closefd=False) as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())


def _parts(relative: str) -> tuple[str, ...]:
    parts = tuple(relative.split("/"))
    if not parts or any(part in ("", ".", "..") or "\\" in part for part in parts):
        raise ValueError("unsafe artifact path")
    return parts


def _open_child(parent: int, name: str, *, create: bool) -> int:
    if create:
        try:
            os.mkdir(name, 0o700, dir_fd=parent)
        except FileExistsError:
            pass
    fd = os.open(name, _FLAGS, dir_fd=parent)
    info = os.fstat(fd)
    if info.st_uid != os.geteuid() or info.st_mode & 0o022:
        os.close(fd)
        raise ValueError("artifact directory is not privately writable")
    return fd


def _descend(root: int, parts: tuple[str, ...], *, create: bool) -> int:
    fd = os.dup(root)
    try:
        for component in parts:
            child = _open_child(fd, component, create=create)
            os.close(fd)
            fd = child
        return fd
    except BaseException:
        os.close(fd)
        raise


def _unchanged(root: int, parts: tuple[str, ...], expected: int) -> None:
    current = _descend(root, parts, create=False)
    try:
        before, after = os.fstat(expected), os.fstat(current)
        if (before.st_dev, before.st_ino) != (after.st_dev, after.st_ino):
            raise ValueError("artifact directory was replaced")
    finally:
        os.close(current)


def _snapshot(
    parent: int, name: str, digest: str | None, maximum: int = _LIMIT
) -> bytes:
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
    try:
        before = os.fstat(fd)
        if not stat.S_ISREG(before.st_mode) or before.st_uid != os.geteuid():
            raise ValueError("artifact is not an owned ordinary file")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            data = stream.read(maximum + 1)
        after = os.fstat(fd)
        visible = os.stat(name, dir_fd=parent, follow_symlinks=False)

        def identity(x: os.stat_result) -> tuple[int, int, int, int, int]:
            return (x.st_dev, x.st_ino, x.st_size, x.st_mtime_ns, x.st_ctime_ns)

        if (
            len(data) > maximum
            or identity(before) != identity(after)
            or identity(after) != identity(visible)
            or (digest is not None and hashlib.sha256(data).hexdigest() != digest)
        ):
            raise ValueError("artifact changed or differs from validated digest")
        return data
    finally:
        os.close(fd)


def _check_scratch_root(fd: int, path: Path) -> None:
    info = os.fstat(fd)
    visible = path.lstat()
    if (
        not stat.S_ISDIR(visible.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o700
        or (info.st_dev, info.st_ino) != (visible.st_dev, visible.st_ino)
    ):
        raise ValueError("scratch root was replaced or is not private")


def verify_promoted_artifact(root: Path, relative: str, digest: str) -> None:
    """Verify an artifact without following relative path components."""
    parts = _parts(relative)
    fd = os.open(root, _FLAGS)
    try:
        parent = _descend(fd, parts[:-1], create=False)
        try:
            _snapshot(parent, parts[-1], digest)
            _unchanged(fd, parts[:-1], parent)
            held, visible = os.fstat(fd), root.lstat()
            if (held.st_dev, held.st_ino) != (visible.st_dev, visible.st_ino):
                raise ValueError("artifact root was replaced")
        finally:
            os.close(parent)
    finally:
        os.close(fd)


def ensure_run_directory(run: AnchoredRun, relative: str) -> None:
    """Create or confirm private run directories through its held descriptor."""
    parts = _parts(relative)
    run.check()
    child = _descend(run.fd, parts, create=True)
    try:
        _unchanged(run.fd, parts, child)
        run.check()
    finally:
        os.close(child)


def promote_artifacts(
    scratch: Path,
    run: AnchoredRun,
    artifacts: Mapping[str, str],
    evidence: PromotionEvidence,
) -> dict[str, object]:
    """Publish exactly the supplied validated inventory; never overwrite files."""
    evidence.check()
    if not artifacts:
        raise ValueError("empty artifact inventory")
    root = os.open(scratch, _FLAGS)
    try:
        _check_scratch_root(root, scratch)
        published: list[dict[str, object]] = []
        for relative, digest in sorted(artifacts.items()):
            _check_scratch_root(root, scratch)
            parts = _parts(relative)
            if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
                raise ValueError("invalid validated artifact digest")
            source = _descend(root, parts[:-1], create=False)
            dest = _descend(run.fd, parts[:-1], create=True)
            temp = f".{parts[-1]}.{uuid4().hex}.tmp"
            linked = False
            try:
                data = _snapshot(source, parts[-1], digest)
                _unchanged(root, parts[:-1], source)
                run.check()
                _unchanged(run.fd, parts[:-1], dest)
                out = os.open(
                    temp,
                    os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                    0o600,
                    dir_fd=dest,
                )
                try:
                    _write_snapshot_bytes(out, data)
                finally:
                    os.close(out)
                run.check()
                _unchanged(run.fd, parts[:-1], dest)
                os.link(
                    temp,
                    parts[-1],
                    src_dir_fd=dest,
                    dst_dir_fd=dest,
                    follow_symlinks=False,
                )
                linked = True
                run.check()
                _unchanged(run.fd, parts[:-1], dest)
                os.fsync(dest)
                published.append(
                    {"path": relative, "sha256": digest, "size": len(data)}
                )
            except BaseException:
                if linked:
                    os.unlink(parts[-1], dir_fd=dest)
                raise
            finally:
                try:
                    os.unlink(temp, dir_fd=dest)
                except FileNotFoundError:
                    pass
                os.close(source)
                os.close(dest)
        _check_scratch_root(root, scratch)
        return {
            "command": list(evidence.command),
            "source": dict(evidence.source_before),
            "artifacts": published,
        }
    finally:
        os.close(root)


def snapshot_tree(source: Path, target: Path) -> dict[str, str]:
    """Capture regular child outputs in a private tree before semantic checks."""
    src = os.open(source, _FLAGS)
    dst = os.open(target, _FLAGS)
    result: dict[str, str] = {}
    try:
        _check_scratch_root(src, source)
        _check_scratch_root(dst, target)

        stack: list[tuple[int, int, tuple[str, ...], _DirectoryEntries]] = [
            (src, dst, (), os.scandir(src))
        ]
        try:
            while stack:
                source_fd, dest_fd, prefix, entries = stack[-1]
                try:
                    entry = next(entries)
                except StopIteration:
                    if prefix:
                        _unchanged(src, prefix, source_fd)
                    stack.pop()
                    entries.close()
                    if prefix:
                        os.close(source_fd)
                        os.close(dest_fd)
                    continue
                if entry.name in {"pytest-cache", "__pycache__"}:
                    continue
                components = (*prefix, entry.name)
                _parts("/".join(components))
                info = entry.stat(follow_symlinks=False)
                if stat.S_ISDIR(info.st_mode):
                    child = _open_child(source_fd, entry.name, create=False)
                    try:
                        os.mkdir(entry.name, 0o700, dir_fd=dest_fd)
                        target_fd = _open_child(dest_fd, entry.name, create=False)
                        try:
                            child_entries = os.scandir(child)
                        except BaseException:
                            os.close(target_fd)
                            raise
                    except BaseException:
                        os.close(child)
                        raise
                    stack.append((child, target_fd, components, child_entries))
                elif stat.S_ISREG(info.st_mode):
                    data = _snapshot(source_fd, entry.name, None)
                    if len(result) >= 50000:
                        raise ValueError("artifact snapshot has too many files")
                    out = os.open(
                        entry.name,
                        os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                        0o600,
                        dir_fd=dest_fd,
                    )
                    try:
                        _write_snapshot_bytes(out, data)
                    finally:
                        os.close(out)
                    result["/".join(components)] = hashlib.sha256(data).hexdigest()
                else:
                    raise ValueError("artifact snapshot contains non-regular input")
        finally:
            while stack:
                source_fd, dest_fd, prefix, entries = stack.pop()
                entries.close()
                if prefix:
                    os.close(source_fd)
                    os.close(dest_fd)
        _check_scratch_root(src, source)
        _check_scratch_root(dst, target)
        return result
    finally:
        os.close(src)
        os.close(dst)


def snapshot_selected(
    source: Path,
    target: Path,
    names: tuple[str, ...],
    *,
    max_files: int | None = None,
    max_file_bytes: int = _LIMIT,
    max_total_bytes: int | None = None,
) -> dict[str, str]:
    """Capture only selected regular files without traversing unrelated outputs."""
    src = os.open(source, _FLAGS)
    dst = os.open(target, _FLAGS)
    result: dict[str, str] = {}
    try:
        _check_scratch_root(src, source)
        _check_scratch_root(dst, target)
        if (
            not names
            or len(set(names)) != len(names)
            or type(max_file_bytes) is not int
            or not 0 < max_file_bytes <= _LIMIT
            or (
                max_files is not None
                and (
                    type(max_files) is not int
                    or max_files <= 0
                    or len(names) > max_files
                )
            )
            or (
                max_total_bytes is not None
                and (type(max_total_bytes) is not int or max_total_bytes <= 0)
            )
        ):
            raise ValueError("empty or duplicate snapshot selection")
        total = 0
        for name in names:
            parts = _parts(name)
            source_parent = _descend(src, parts[:-1], create=False)
            target_parent = _descend(dst, parts[:-1], create=True)
            try:
                data = _snapshot(source_parent, parts[-1], None, max_file_bytes)
                total += len(data)
                if max_total_bytes is not None and total > max_total_bytes:
                    raise ValueError("snapshot exceeds total byte budget")
                _unchanged(src, parts[:-1], source_parent)
                out = os.open(
                    parts[-1],
                    os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                    0o600,
                    dir_fd=target_parent,
                )
                try:
                    _write_snapshot_bytes(out, data)
                finally:
                    os.close(out)
                result[name] = hashlib.sha256(data).hexdigest()
            finally:
                os.close(source_parent)
                os.close(target_parent)
        _check_scratch_root(src, source)
        _check_scratch_root(dst, target)
        return result
    finally:
        os.close(src)
        os.close(dst)
