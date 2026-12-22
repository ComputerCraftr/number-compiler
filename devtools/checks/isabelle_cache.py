"""Exclusive, source-bound home for persistent Isabelle acceptance heaps."""

from __future__ import annotations

import contextlib
import contextvars
import fcntl
import json
import os
import stat
from collections.abc import Generator
from pathlib import Path

from devtools.git_source import (
    AcceptanceCheckoutError,
    GitSource,
    git_common_directory,
    git_source,
)


class IsabelleCache:
    def __init__(self, root: Path, source: GitSource) -> None:
        self.root = root
        self.home = root / "home"
        self.source = source
        self._retired = False

    @property
    def retired(self) -> bool:
        return self._retired

    def retire(self) -> None:
        """Permit reuse only after checkout and process cleanup are verified."""
        self._retired = True


_ACTIVE_CACHE: contextvars.ContextVar[IsabelleCache | None] = contextvars.ContextVar(
    "active_isabelle_cache", default=None
)


def active_isabelle_cache() -> IsabelleCache | None:
    """Return the cache lease owned by this validation context, if any."""
    return _ACTIVE_CACHE.get()


@contextlib.contextmanager
def isabelle_cache(
    repository: Path, requested: Path, *, landing: bool = False
) -> Generator[IsabelleCache, None, None]:
    """Reserve a dedicated cache until all work and the checkout have retired.

    An interrupted or unconfirmed run leaves an admission marker for inspection.
    The marker is deliberately not automatically cleared on the next invocation.
    """
    repository = repository.resolve(strict=True)
    source = git_source(repository)
    if source.dirty:
        raise AcceptanceCheckoutError("Isabelle cache requires clean committed source")
    if requested.is_symlink():
        raise AcceptanceCheckoutError("Isabelle cache root must not be a symlink")
    root = requested.resolve()
    if root == repository or root in repository.parents or repository in root.parents:
        raise AcceptanceCheckoutError("Isabelle cache must be outside the repository")
    root.mkdir(parents=True, exist_ok=True, mode=0o700)
    if root.stat().st_uid != os.getuid() or root.stat().st_mode & 0o077:
        raise AcceptanceCheckoutError("Isabelle cache has a different owner")

    flags = os.O_RDWR | os.O_CREAT | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(root / "lock", flags, 0o600)
    except OSError as error:
        raise AcceptanceCheckoutError(
            f"cannot open Isabelle cache lock: {error}"
        ) from error
    with os.fdopen(fd, "r+") as lease:
        info = os.fstat(lease.fileno())
        if (
            not stat.S_ISREG(info.st_mode)
            or info.st_uid != os.getuid()
            or info.st_nlink != 1
        ):
            raise AcceptanceCheckoutError(
                "Isabelle cache lock is not an owned regular file"
            )
        try:
            fcntl.flock(lease.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise AcceptanceCheckoutError("Isabelle cache is already in use") from error
        identity = {"git_common_dir": str(git_common_directory(repository))}
        owner = root / "owner.json"
        if owner.is_symlink():
            raise AcceptanceCheckoutError(
                "Isabelle cache identity must not be a symlink"
            )
        if owner.exists():
            owner_stat = owner.stat()
            if not stat.S_ISREG(owner_stat.st_mode) or owner_stat.st_uid != os.getuid():
                raise AcceptanceCheckoutError(
                    "Isabelle cache identity is not an owned regular file"
                )
            try:
                saved = json.loads(owner.read_text(encoding="utf-8"))
            except (ValueError, OSError) as error:
                raise AcceptanceCheckoutError(
                    "invalid Isabelle cache identity"
                ) from error
            if saved != identity:
                raise AcceptanceCheckoutError(
                    "Isabelle cache belongs to another repository"
                )
        else:
            if any(path.name != "lock" for path in root.iterdir()):
                raise AcceptanceCheckoutError(
                    "uninitialized Isabelle cache is not empty"
                )
            with owner.open("x", encoding="utf-8") as stream:
                json.dump(identity, stream)
        marker = root / "active.json"
        worktree = root / "worktree"
        if (
            marker.exists()
            or marker.is_symlink()
            or worktree.exists()
            or worktree.is_symlink()
        ):
            raise AcceptanceCheckoutError("Isabelle cache has an unresolved prior run")
        # Reserve a stable writable namespace independently of session names.
        # Existing homes acquire a lane only after exclusive, clean admission.
        lane = root / "lane"
        wanted = "landing" if landing else "research"
        if lane.is_symlink():
            raise AcceptanceCheckoutError("invalid Isabelle cache lane link")
        if lane.exists():
            saved_lane = lane.lstat()
            if (
                not stat.S_ISREG(saved_lane.st_mode)
                or saved_lane.st_nlink != 1
                or saved_lane.st_uid != os.getuid()
                or lane.read_text(encoding="ascii") != wanted
            ):
                raise AcceptanceCheckoutError("Isabelle cache belongs to another lane")
        else:
            with lane.open("x", encoding="ascii") as stream:
                stream.write(wanted)
        home = root / "home"
        if home.is_symlink():
            raise AcceptanceCheckoutError("Isabelle cache home must not be a symlink")
        home.mkdir(exist_ok=True, mode=0o700)
        if (
            not home.is_dir()
            or home.stat().st_uid != os.getuid()
            or home.stat().st_mode & 0o077
        ):
            raise AcceptanceCheckoutError(
                "Isabelle cache home is not private and owned"
            )
        with marker.open("x", encoding="utf-8") as stream:
            json.dump({"pid": os.getpid(), "source": source.as_dict()}, stream)
        cache = IsabelleCache(root, source)
        active = _ACTIVE_CACHE.set(cache)
        try:
            yield cache
        finally:
            _ACTIVE_CACHE.reset(active)
            if cache.retired:
                receipt = root / f".last-run-{os.getpid()}.tmp"
                with receipt.open("x", encoding="utf-8") as stream:
                    json.dump(
                        {
                            "source": source.as_dict(),
                            "cleanup_confirmed": True,
                            "checkout_retired": True,
                        },
                        stream,
                    )
                os.replace(receipt, root / "last-run.json")
                marker.unlink()
