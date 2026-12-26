"""Fail closed before writing durable release receipt evidence."""

from __future__ import annotations

import hashlib
import os
import stat
import subprocess
from pathlib import Path

from devtools.git_source import git_common_directory

_FORBIDDEN = tuple(
    Path(p) for p in ("/tmp", "/private/tmp", "/var/folders", "/private/var/folders")
)


def contains_volatile_reference(text: str) -> bool:
    """Detect volatile absolute paths in a serialized evidence value."""
    return any(f"{path}/" in text or f'"{path}"' in text for path in _FORBIDDEN)


def _absolute(path: Path) -> Path:
    return Path(os.path.abspath(os.fspath(path)))


def _git(repository: Path, *args: str) -> bytes:
    return subprocess.run(
        ("git", "-C", str(repository), *args),
        check=True,
        capture_output=True,
    ).stdout


def _inspect_secure_ancestors(path: Path) -> None:
    """Open every existing directory without following links, then recheck it."""
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    descriptor = os.open("/", flags)
    try:
        for component in path.parts[1:]:
            try:
                child = os.open(component, flags, dir_fd=descriptor)
            except FileNotFoundError:
                break
            try:
                info = os.fstat(child)
                visible = os.stat(component, dir_fd=descriptor, follow_symlinks=False)
                if not stat.S_ISDIR(info.st_mode) or (info.st_dev, info.st_ino) != (
                    visible.st_dev,
                    visible.st_ino,
                ):
                    raise ValueError("durable receipt ancestor changed while opening")
                if info.st_uid not in (0, os.geteuid()) or info.st_mode & 0o022:
                    raise ValueError("durable receipt ancestor is not safely owned")
            except BaseException:
                os.close(child)
                raise
            os.close(descriptor)
            descriptor = child
    finally:
        os.close(descriptor)


def require_private_store(path: Path, repository: Path) -> Path:
    """Check a durable store root is owned by this user and private."""
    root = require_durable_receipt_root(path, repository)
    info = root.stat(follow_symlinks=False)
    if (
        not stat.S_ISDIR(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o700
    ):
        raise ValueError("durable receipt store must be owned and mode 0700")
    return root


def _registered_worktrees(repository: Path) -> list[Path]:
    inventory = _git(repository, "worktree", "list", "--porcelain", "-z")
    roots: list[Path] = []
    for record in inventory.split(b"\0"):
        if record.startswith(b"worktree "):
            raw = os.fsdecode(record[len(b"worktree ") :])
            roots.extend(
                (_absolute(Path(raw)), _absolute(Path(raw)).resolve(strict=False))
            )
    if not roots:
        raise ValueError("cannot identify registered Git worktrees")
    return roots


def require_durable_receipt_root(path: Path, repository: Path) -> Path:
    """Reject temporary and all registered worktree paths, including aliases."""
    lexical = _absolute(path)
    canonical = lexical.resolve(strict=False)
    for candidate in (lexical, canonical):
        if any(
            candidate == root or candidate.is_relative_to(root) for root in _FORBIDDEN
        ):
            raise ValueError("durable receipt path is under a temporary root")
    roots = _registered_worktrees(repository)
    if any(
        canonical == root
        or canonical.is_relative_to(root)
        or lexical == root
        or lexical.is_relative_to(root)
        for root in roots
    ):
        raise ValueError("durable receipt path is inside a Git worktree")
    _inspect_secure_ancestors(lexical)
    return canonical


def require_active_handoff(
    repository: Path,
    worktree: Path,
    revision: str,
    *,
    branch: str,
    plan: Path | None = None,
    plan_sha256: str | None = None,
    archive_root: Path | None = None,
) -> Path:
    """Verify a persistent, named, clean checkout before an active handoff."""
    root = worktree.resolve(strict=True)
    common = git_common_directory(root)
    expected_common = git_common_directory(repository)
    source_root = common.parent
    archive = (
        archive_root or source_root.with_name(source_root.name + "-run-archive")
    ).resolve(strict=False)
    for path in (_absolute(worktree), root, common):
        if any(path == base or path.is_relative_to(base) for base in _FORBIDDEN):
            raise ValueError("active handoff uses a temporary path")
        if path == archive or path.is_relative_to(archive):
            raise ValueError("active handoff uses an archive path")
    if common != expected_common:
        raise ValueError("active handoff belongs to a different Git repository")
    registered = _registered_worktrees(root)
    top = Path(os.fsdecode(_git(root, "rev-parse", "--show-toplevel")).strip()).resolve(
        strict=True
    )
    if root != top or root not in registered:
        raise ValueError("active handoff is not a registered worktree root")
    if not branch.startswith("refs/heads/"):
        raise ValueError("active handoff requires a named local branch")

    def check_checkout() -> None:
        try:
            actual_branch = os.fsdecode(
                _git(root, "symbolic-ref", "-q", "HEAD")
            ).strip()
            actual_revision = os.fsdecode(_git(root, "rev-parse", "HEAD")).strip()
            dirty = _git(root, "status", "--porcelain", "--untracked-files=all")
        except subprocess.CalledProcessError as error:
            raise ValueError("active handoff checkout cannot be verified") from error
        if actual_branch != branch or actual_revision != revision or dirty:
            raise ValueError("active handoff checkout is detached, dirty, or changed")

    check_checkout()
    if (plan is None) != (plan_sha256 is None):
        raise ValueError("active handoff plan and digest must be supplied together")
    if plan is not None and plan_sha256 is not None:
        if plan.is_absolute() or ".." in plan.parts or not plan.parts:
            raise ValueError("active handoff plan must be a relative tracked path")
        try:
            _git(root, "ls-files", "--error-unmatch", "--", str(plan))
            blob = _git(root, "show", f"HEAD:{plan.as_posix()}")
        except subprocess.CalledProcessError as error:
            raise ValueError("active handoff plan is not tracked at the tip") from error
        candidate = root / plan
        if (
            candidate.is_symlink()
            or not candidate.resolve(strict=True).is_relative_to(root)
            or not candidate.is_file()
            or candidate.read_bytes() != blob
        ):
            raise ValueError("active handoff plan differs from its tracked content")
        if hashlib.sha256(blob).hexdigest() != plan_sha256:
            raise ValueError("active handoff plan digest differs")
    check_checkout()
    return root


def durable_receipt_root(repository: Path) -> Path:
    """Return a stable per-repository store, overridable by the environment."""
    override = os.environ.get("NUMBER_COMPILER_RECEIPT_ROOT")
    if override:
        return require_durable_receipt_root(Path(override), repository)
    common = os.fsdecode(
        _git(repository, "rev-parse", "--path-format=absolute", "--git-common-dir")
    ).strip()
    if not common:
        raise ValueError("missing Git common directory")
    key = hashlib.sha256(os.fsencode(Path(common).resolve(strict=True))).hexdigest()[
        :20
    ]
    root = Path.home() / ".local" / "share" / "number-compiler" / "receipts" / key
    return require_durable_receipt_root(root, repository)


def ensure_private_run_store(repository: Path) -> Path:
    """Create a first-use store without relaxing existing permissions or links."""
    root = durable_receipt_root(repository)
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    descriptor = os.open("/", flags)
    current = Path("/")
    try:
        for component in root.parts[1:]:
            try:
                os.mkdir(component, 0o700, dir_fd=descriptor)
            except FileExistsError:
                pass
            child = os.open(component, flags, dir_fd=descriptor)
            try:
                opened = os.fstat(child)
                visible = os.stat(component, dir_fd=descriptor, follow_symlinks=False)
                if (
                    not stat.S_ISDIR(visible.st_mode)
                    or (opened.st_dev, opened.st_ino)
                    != (visible.st_dev, visible.st_ino)
                    or opened.st_uid not in (0, os.geteuid())
                    or opened.st_mode & 0o022
                ):
                    raise ValueError("unsafe durable store ancestor")
                current /= component
                if current == root and (
                    opened.st_uid != os.geteuid()
                    or stat.S_IMODE(opened.st_mode) != 0o700
                ):
                    raise ValueError(
                        "durable receipt store must be owned and mode 0700"
                    )
            except BaseException:
                os.close(child)
                raise
            os.close(descriptor)
            descriptor = child
        try:
            os.mkdir("runs", 0o700, dir_fd=descriptor)
        except FileExistsError:
            pass
        runs_fd = os.open("runs", flags, dir_fd=descriptor)
        try:
            opened = os.fstat(runs_fd)
            visible = os.stat("runs", dir_fd=descriptor, follow_symlinks=False)
            if (
                not stat.S_ISDIR(visible.st_mode)
                or (opened.st_dev, opened.st_ino) != (visible.st_dev, visible.st_ino)
                or opened.st_uid != os.geteuid()
                or stat.S_IMODE(opened.st_mode) != 0o700
            ):
                raise ValueError("durable run store must be owned and mode 0700")
            _check_directory_identity(descriptor, root, repository)
            _check_directory_identity(runs_fd, root / "runs", repository)
            os.fsync(descriptor)
        finally:
            os.close(runs_fd)
    finally:
        os.close(descriptor)
    require_private_store(root, repository)
    return require_private_store(root / "runs", repository)


def _open_directory(path: Path) -> int:
    """Open a directory by a no-follow descriptor chain."""
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    fd = os.open("/", flags)
    try:
        for part in path.parts[1:]:
            child = os.open(part, flags, dir_fd=fd)
            info = os.fstat(child)
            if info.st_uid not in (0, os.geteuid()) or info.st_mode & 0o022:
                os.close(child)
                raise ValueError("unsafe durable receipt ancestor")
            os.close(fd)
            fd = child
        return fd
    except BaseException:
        os.close(fd)
        raise


def _check_directory_identity(fd: int, directory: Path, repository: Path) -> None:
    require_durable_receipt_root(directory, repository)
    visible = os.stat(directory, follow_symlinks=False)
    opened = os.fstat(fd)
    if not stat.S_ISDIR(visible.st_mode) or (visible.st_dev, visible.st_ino) != (
        opened.st_dev,
        opened.st_ino,
    ):
        raise ValueError("durable receipt directory was replaced")


def write_durable_receipt(path: Path, payload: bytes, repository: Path) -> None:
    """Atomically publish validated bytes relative to a held no-follow directory."""
    from uuid import uuid4

    parent = require_durable_receipt_root(path.parent, repository)
    fd = _open_directory(parent)
    temporary = f".{path.name}.{uuid4().hex}.tmp"
    published = False
    try:
        _check_directory_identity(fd, parent, repository)
        output = os.open(
            temporary,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
            0o600,
            dir_fd=fd,
        )
        try:
            os.fchmod(output, 0o600)
            with os.fdopen(output, "wb", closefd=False) as stream:
                stream.write(payload)
                stream.flush()
                os.fsync(stream.fileno())
        finally:
            os.close(output)
        _check_directory_identity(fd, parent, repository)
        os.link(
            temporary, path.name, src_dir_fd=fd, dst_dir_fd=fd, follow_symlinks=False
        )
        published = True
        _check_directory_identity(fd, parent, repository)
        os.fsync(fd)
    except BaseException:
        if published:
            os.unlink(path.name, dir_fd=fd)
        raise
    finally:
        try:
            os.unlink(temporary, dir_fd=fd)
        except FileNotFoundError:
            pass
        os.close(fd)


def _open_archive_child(parent: int, name: str, *, private: bool) -> int:
    """Create or open one no-follow archive directory under a held parent."""
    try:
        os.mkdir(name, 0o700, dir_fd=parent)
    except FileExistsError:
        pass
    child = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=parent)
    try:
        info = os.fstat(child)
        if private:
            if info.st_uid != os.geteuid() or stat.S_IMODE(info.st_mode) != 0o700:
                raise ValueError("archive child is not private")
        elif info.st_uid not in (0, os.geteuid()) or info.st_mode & 0o022:
            raise ValueError("unsafe archive ancestor")
        return child
    except BaseException:
        os.close(child)
        raise


class DurableArchive:
    """A fresh archive whose writes remain rooted at one held directory inode."""

    def __init__(self, root: Path, repository: Path) -> None:
        self.repository = repository
        self.root = require_durable_receipt_root(root, repository)
        self.inventory = _git(repository, "worktree", "list", "--porcelain", "-z")
        self.sealed = False
        flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
        parent = os.open("/", flags)
        try:
            for component in self.root.parts[1:-1]:
                child = _open_archive_child(parent, component, private=False)
                os.close(parent)
                parent = child
            _check_directory_identity(parent, self.root.parent, repository)
            os.mkdir(self.root.name, 0o700, dir_fd=parent)
            self.fd = os.open(self.root.name, flags, dir_fd=parent)
            os.fsync(parent)
        finally:
            os.close(parent)
        try:
            self.verify_inventory()
        except BaseException:
            os.close(self.fd)
            raise

    def check(self) -> None:
        # Per-object checks need no process launch. The held root and visible
        # no-follow path must continue to denote the same private directory.
        _inspect_secure_ancestors(self.root)
        visible = os.stat(self.root, follow_symlinks=False)
        info = os.fstat(self.fd)
        if not stat.S_ISDIR(visible.st_mode) or (visible.st_dev, visible.st_ino) != (
            info.st_dev,
            info.st_ino,
        ):
            raise ValueError("archive root was replaced")
        if info.st_uid != os.geteuid() or stat.S_IMODE(info.st_mode) != 0o700:
            raise ValueError("archive root is not private")

    def verify_inventory(self) -> None:
        """Recheck the complete worktree inventory at transaction boundaries."""
        self.check()
        if (
            _git(self.repository, "worktree", "list", "--porcelain", "-z")
            != self.inventory
        ):
            raise ValueError("Git worktree inventory changed during archival")
        if require_durable_receipt_root(self.root, self.repository) != self.root:
            raise ValueError("archive path changed during archival")

    def _check_child(self, fd: int, parts: list[str]) -> None:
        self.check()
        current = os.dup(self.fd)
        try:
            for component in parts:
                child = os.open(
                    component,
                    os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                    dir_fd=current,
                )
                os.close(current)
                current = child
            visible = os.fstat(current)
            held = os.fstat(fd)
            if (visible.st_dev, visible.st_ino) != (held.st_dev, held.st_ino):
                raise ValueError("archive child was replaced")
        finally:
            os.close(current)

    def write(self, name: str, data: bytes) -> None:
        """Publish one immutable archive object without reopening the root."""
        from uuid import uuid4

        if self.sealed:
            raise ValueError("archive is already sealed")
        is_index = name == "index.json"
        if is_index:
            self.verify_inventory()
        parts = name.split("/")
        if not parts or any(part in ("", ".", "..") for part in parts):
            raise ValueError("invalid archive object path")
        self.check()
        fd = os.dup(self.fd)
        temporary = f".{parts[-1]}.{uuid4().hex}.tmp"
        published = False
        try:
            for component in parts[:-1]:
                child = _open_archive_child(fd, component, private=True)
                os.close(fd)
                fd = child
            dest = os.open(
                temporary,
                os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                0o600,
                dir_fd=fd,
            )
            try:
                with os.fdopen(dest, "wb", closefd=False) as stream:
                    stream.write(data)
                    stream.flush()
                    os.fsync(stream.fileno())
                os.fchmod(dest, 0o400)
                os.fsync(dest)
            finally:
                os.close(dest)
            self._check_child(fd, parts[:-1])
            os.link(
                temporary,
                parts[-1],
                src_dir_fd=fd,
                dst_dir_fd=fd,
                follow_symlinks=False,
            )
            published = True
            self._check_child(fd, parts[:-1])
            if is_index:
                self.verify_inventory()
            os.fsync(fd)
            if is_index:
                self.sealed = True
        except BaseException:
            if published:
                os.unlink(parts[-1], dir_fd=fd)
            raise
        finally:
            try:
                os.unlink(temporary, dir_fd=fd)
            except FileNotFoundError:
                pass
            os.close(fd)

    def close(self) -> None:
        os.close(self.fd)

    def __enter__(self) -> DurableArchive:
        return self

    def __exit__(self, exc_type: object, _exc: object, _tb: object) -> None:
        try:
            if exc_type is None:
                try:
                    self.verify_inventory()
                except BaseException:
                    if self.sealed:
                        try:
                            os.unlink("index.json", dir_fd=self.fd)
                            os.fsync(self.fd)
                        except FileNotFoundError:
                            pass
                    raise
        finally:
            self.close()


class AnchoredRun:
    """Hold the run directory while publishing authoritative JSON."""

    def __init__(self, root: Path, repository: Path) -> None:
        self.repository = repository
        self.root = require_durable_receipt_root(root, repository)
        parent = _open_directory(self.root.parent)
        try:
            _check_directory_identity(parent, self.root.parent, repository)
            os.mkdir(self.root.name, 0o700, dir_fd=parent)
            self.fd = os.open(
                self.root.name,
                os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                dir_fd=parent,
            )
            os.fsync(parent)
        finally:
            os.close(parent)
        try:
            self.check()
        except BaseException:
            os.close(self.fd)
            raise

    def check(self) -> None:
        _check_directory_identity(self.fd, self.root, self.repository)
        info = os.fstat(self.fd)
        if info.st_uid != os.geteuid() or stat.S_IMODE(info.st_mode) != 0o700:
            raise ValueError("run directory is not private")

    def write(self, name: str, payload: bytes, *, replace: bool) -> None:
        from uuid import uuid4

        if name in ("", ".", "..") or "/" in name or "\\" in name:
            raise ValueError("invalid receipt filename")
        self.check()
        temporary = f".{name}.{uuid4().hex}.tmp"
        fd = os.open(
            temporary,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
            0o600,
            dir_fd=self.fd,
        )
        try:
            os.fchmod(fd, 0o600)
            with os.fdopen(fd, "wb", closefd=False) as stream:
                stream.write(payload)
                stream.flush()
                os.fsync(stream.fileno())
        finally:
            os.close(fd)
        published = False
        try:
            self.check()
            if replace:
                os.replace(temporary, name, src_dir_fd=self.fd, dst_dir_fd=self.fd)
            else:
                os.link(
                    temporary,
                    name,
                    src_dir_fd=self.fd,
                    dst_dir_fd=self.fd,
                    follow_symlinks=False,
                )
            published = True
            self.check()
            os.fsync(self.fd)
        except BaseException:
            if published:
                os.unlink(name, dir_fd=self.fd)
            raise
        finally:
            try:
                os.unlink(temporary, dir_fd=self.fd)
            except FileNotFoundError:
                pass

    def close(self) -> None:
        os.close(self.fd)


def read_validated_scratch(path: Path, maximum: int) -> tuple[bytes, str]:
    """Read a stable ordinary child artifact without following its final link."""
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        before = os.fstat(fd)
        if not stat.S_ISREG(before.st_mode) or before.st_uid != os.geteuid():
            raise ValueError("scratch artifact is not an owned regular file")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            data = stream.read(maximum + 1)
        after = os.fstat(fd)
        visible = path.lstat()
        if (
            len(data) > maximum
            or (
                before.st_dev,
                before.st_ino,
                before.st_size,
                before.st_mtime_ns,
                before.st_ctime_ns,
            )
            != (
                after.st_dev,
                after.st_ino,
                after.st_size,
                after.st_mtime_ns,
                after.st_ctime_ns,
            )
            or (visible.st_dev, visible.st_ino) != (after.st_dev, after.st_ino)
        ):
            raise ValueError("scratch artifact changed or exceeded its bound")
        return data, hashlib.sha256(data).hexdigest()
    finally:
        os.close(fd)
