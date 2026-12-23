"""Opt-in, in-process pauses throughout Python acceptance."""

from __future__ import annotations

import os
import select
import shutil
import stat
import sys
from hashlib import sha256
from pathlib import Path

from devtools.checks.process_guard import (
    DEADLINE_ENV,
    GUARDED_COMMAND_ENV,
    GUARDED_PARENT_PID_ENV,
    remaining_deadline_seconds,
)
from devtools.checks.pyright_policy import node_executable, pyright_entrypoint
from devtools.git_source import git_source
from devtools.runs import EvidenceRun


def _file_signature(path: Path) -> tuple[int, int, int, int, int, str]:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"cooperative input is not a regular file: {path}")
    stat = path.stat()
    digest = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    after = path.stat()
    identity = (
        stat.st_dev,
        stat.st_ino,
        stat.st_size,
        stat.st_mtime_ns,
        stat.st_ctime_ns,
    )
    if identity != (
        after.st_dev,
        after.st_ino,
        after.st_size,
        after.st_mtime_ns,
        after.st_ctime_ns,
    ):
        raise ValueError("cooperative input changed while inspected")
    return (*identity, digest.hexdigest())


def evidence_signature(directory: Path, path: Path) -> tuple[object, ...]:
    """Bind installed venv launcher links and their base interpreter."""
    if not path.is_symlink():
        return _file_signature(path)
    allowed = {
        directory / f"package-{kind}/checks/package_release/installed/environment/bin"
        for kind in ("native", "pure")
    }
    base = Path(sys.executable).resolve(strict=True)
    names = {"python", "python3", f"python3.{sys.version_info.minor}"}
    if (
        path.parent not in allowed
        or path.name not in names
        or path.resolve(strict=True) != base
    ):
        raise ValueError("unexpected cooperative evidence link")
    info = path.lstat()
    return (
        info.st_dev,
        info.st_ino,
        info.st_ctime_ns,
        os.readlink(path),
        _file_signature(base),
    )


def _snapshot(run: EvidenceRun, repository: Path) -> tuple[object, ...]:
    sources = (git_source(run.root), git_source(repository))
    if any(source.dirty for source in sources) or sources[0] != sources[1]:
        raise ValueError("cooperative source is dirty or differs from repository")
    paths = sorted(
        path for path in run.path.rglob("*") if path.is_file() or path.is_symlink()
    )
    evidence = tuple(
        (str(p.relative_to(run.path)), evidence_signature(run.path, p)) for p in paths
    )
    tools: list[tuple[str, tuple[int, int, int, int, int, str]]] = []
    for executable in (sys.executable, node_executable(), shutil.which("npm")):
        if executable is not None:
            path = Path(executable).resolve(strict=True)
            tools.append((str(path), _file_signature(path)))
    try:
        package = pyright_entrypoint(run.root).parent
    except (OSError, ValueError, RuntimeError):
        package_files: tuple[object, ...] = ()
    else:
        package_files = tuple(
            (str(path.relative_to(package)), _file_signature(path))
            for path in sorted(package.rglob("*"))
            if path.is_file()
        )
    return (
        os.getpid(),
        os.getcwd(),
        tuple(sorted(os.environ.items())),
        sources,
        evidence,
        tuple(tools),
        package_files,
    )


class PythonTurn:
    """Wait on a caller-owned duplex FD; EOF or drift aborts the entire run."""

    def __init__(self, run: EvidenceRun, repository: Path, fd: int) -> None:
        if type(fd) is not int or fd < 3:
            raise ValueError("cooperative control requires a nonstandard duplex FD")
        if not stat.S_ISSOCK(os.fstat(fd).st_mode):
            raise ValueError("cooperative control requires a socket FD")
        self._require_unleased()
        self.run, self.repository, self.fd = run, repository, fd
        self.pid = os.getpid()

    @staticmethod
    def _require_unleased() -> None:
        # A long-lived outer guard owns the exclusive heavy lease throughout
        # the pause. Refuse stale tokens as well as live inherited leases.
        if GUARDED_COMMAND_ENV in os.environ or GUARDED_PARENT_PID_ENV in os.environ:
            raise ValueError(
                "cooperative Python turns require no inherited guard lease"
            )

    def __call__(self, boundary: str) -> None:
        if os.getpid() != self.pid or not boundary.isascii() or "\n" in boundary:
            raise ValueError("invalid cooperative boundary")
        self._require_unleased()
        before = _snapshot(self.run, self.repository)
        message = (boundary + "\n").encode("ascii")
        if (
            DEADLINE_ENV in os.environ
            and not select.select([], [self.fd], [], remaining_deadline_seconds())[1]
        ):
            raise TimeoutError("turn notification exceeded admission deadline")
        if os.write(self.fd, message) != len(message):
            raise ValueError("incomplete cooperative boundary")
        if (
            DEADLINE_ENV in os.environ
            and not select.select([self.fd], [], [], remaining_deadline_seconds())[0]
        ):
            raise TimeoutError("turn wait exceeded admission deadline")
        if os.read(self.fd, 1) != b"C":
            raise ValueError("cooperative controller closed or refused continuation")
        self._require_unleased()
        if _snapshot(self.run, self.repository) != before:
            raise ValueError("acceptance inputs changed during cooperative yield")
