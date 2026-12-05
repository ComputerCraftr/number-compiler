"""Exclusive, source-bound home for persistent Isabelle acceptance heaps."""

from __future__ import annotations

import contextlib
import fcntl
import json
import os
import stat
from collections.abc import Generator
from pathlib import Path

from devtools.git_source import AcceptanceCheckoutError, _git, git_source


class IsabelleCache:
    def __init__(self, root: Path) -> None:
        self.root = root
        self.home = root / "home"
        self._retired = False

    def retire(self) -> None:
        """Permit reuse only after checkout and process cleanup are verified."""
        self._retired = True


@contextlib.contextmanager
def isabelle_cache(
    repository: Path, requested: Path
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
    requested.mkdir(parents=True, exist_ok=True, mode=0o700)
    root = requested.resolve(strict=True)
    if root == repository or root in repository.parents or repository in root.parents:
        raise AcceptanceCheckoutError("Isabelle cache must be outside the repository")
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
        common_dir = Path(
            _git(repository, "rev-parse", "--path-format=absolute", "--git-common-dir")
        )
        identity = {"git_common_dir": str(common_dir.resolve(strict=True))}
        owner = root / "owner.json"
        if owner.is_symlink():
            raise AcceptanceCheckoutError(
                "Isabelle cache identity must not be a symlink"
            )
        if owner.exists():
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
        cache = IsabelleCache(root)
        try:
            yield cache
        finally:
            if cache._retired:
                marker.unlink()
