"""Inspect current-user command arguments, working directories and open files."""

from __future__ import annotations

import ctypes
import errno
import os
import struct
import subprocess
import sys
from collections.abc import Callable, Iterable, Iterator, Mapping
from contextlib import suppress
from dataclasses import dataclass
from pathlib import Path

from devtools.darwin_sysctl import process_sysctl


class InspectionUnavailable(ValueError):
    """Process evidence was incomplete, so a cleanup must stop."""


class _IncompleteDarwinFiles(InspectionUnavailable):
    """A live process may have changed its file descriptors during lsof."""


@dataclass(frozen=True, slots=True)
class ProcessEvidence:
    cwd: Path
    arguments: tuple[str, ...]
    open_paths: tuple[Path, ...]


def _command(*arguments: str) -> bytes:
    result = subprocess.run(arguments, capture_output=True, check=True, timeout=15)
    if result.stderr:
        raise InspectionUnavailable(
            f"process inspection is unavailable: {arguments[0]} reported a diagnostic"
        )
    return result.stdout


def _owned_pids() -> set[int]:
    uid = os.geteuid()
    owned: set[int] = set()
    for row in _command("ps", "-axo", "pid=,uid=,ruid=,stat=").splitlines():
        pid, effective, real, state = row.split()
        if uid in (int(effective), int(real)) and not state.startswith((b"Z", b"X")):
            owned.add(int(pid))
    if os.getpid() not in owned:
        raise InspectionUnavailable(
            "process inspection is unavailable: ps omitted the current process"
        )
    return owned


def _linux_evidence(pid: int) -> ProcessEvidence | None:
    process = Path("/proc") / str(pid)
    raw = (process / "cmdline").read_bytes()
    if not raw:
        # Kernel threads have no userspace cwd, argv or local files to inspect.
        if b"Kthread:\t1" in (process / "status").read_bytes().splitlines():
            return None
        raise ProcessLookupError(errno.ESRCH, "empty process arguments", pid)
    cwd = Path(os.readlink(process / "cwd"))
    opened: list[Path] = []
    for descriptor in (process / "fd").iterdir():
        # Individual descriptors may close while the owning process stays live.
        with suppress(FileNotFoundError):
            name = os.readlink(descriptor)
            if name.startswith("/"):
                opened.append(Path(name))
    return ProcessEvidence(
        cwd,
        tuple(os.fsdecode(arg) for arg in raw.removesuffix(b"\0").split(b"\0")),
        tuple(opened),
    )


def _darwin_arguments() -> Callable[[int], tuple[str, ...]]:
    # ps on Darwin flattens argv, losing the boundaries of paths with spaces.
    # KERN_PROCARGS2 returns argc, the executable path, argv and the environment.
    size = int(_command("sysctl", "-n", "kern.argmax"))
    if not 0 < size <= 16 * 1024**2:
        raise InspectionUnavailable(
            "process inspection is unavailable: invalid Darwin argument limit"
        )
    buffer = ctypes.create_string_buffer(size)
    read = process_sysctl()

    def arguments(pid: int) -> tuple[str, ...]:
        mib = (ctypes.c_int * 3)(1, 49, pid)  # CTL_KERN, KERN_PROCARGS2
        length = ctypes.c_size_t(size)
        if read(mib, len(mib), buffer, ctypes.byref(length), None, 0) != 0:
            raise OSError(
                ctypes.get_errno(), "cannot read Darwin process arguments", pid
            )
        (argc,) = struct.unpack_from("=i", buffer)
        _, separator, payload = buffer.raw[4 : length.value].partition(b"\0")
        words = payload.lstrip(b"\0").split(b"\0", argc)
        if not separator or argc <= 0 or len(words) <= argc:
            raise InspectionUnavailable(
                f"process inspection is unavailable: incomplete argv for PID {pid}"
            )
        return tuple(os.fsdecode(word) for word in words[:argc])

    return arguments


def darwin_open_paths(
    output: bytes, owned: set[int], *, effective_uids: Mapping[int, int] | None = None
) -> dict[int, list[tuple[bytes, Path]]]:
    """Parse NUL-delimited lsof fields, including paths with whitespace."""
    paths: dict[int, list[tuple[bytes, Path]]] = {}
    pid: int | None = None
    for row in output.split(b"\0\n"):
        if not row:
            continue
        fields = {field[:1]: field[1:] for field in row.split(b"\0") if field}
        if b"p" in fields:
            pid = int(fields[b"p"])
            expected_uid = (
                os.geteuid() if effective_uids is None else effective_uids.get(pid, -1)
            )
            if pid in owned and int(fields.get(b"u", b"-1")) != expected_uid:
                raise InspectionUnavailable(
                    f"process inspection is unavailable: lsof UID differs for PID {pid}"
                )
            continue
        if pid is None or pid not in owned:
            continue
        descriptor = fields.get(b"f", b"")
        name = fields.get(b"n", b"")
        if descriptor == b"NOFD":
            raise _IncompleteDarwinFiles(
                f"process inspection is unavailable: lsof could not open PID {pid}"
            )
        if descriptor == b"cwd" or descriptor.isdigit():
            if name.startswith(b"/"):
                paths.setdefault(pid, []).append((descriptor, Path(os.fsdecode(name))))
            elif descriptor == b"cwd" or fields.get(b"t", b"") in {b"REG", b"DIR", b""}:
                raise _IncompleteDarwinFiles(
                    f"process inspection is unavailable: unreported file path for PID {pid}"
                )
    return paths


def _darwin_process_identity(pid: int) -> tuple[int, int]:
    """Bind an individually inspected PID to current numeric ownership."""
    try:
        rows = _command(
            "ps", "-p", str(pid), "-o", "pid=,uid=,ruid=,stat="
        ).splitlines()
    except subprocess.CalledProcessError as error:
        if error.returncode == 1 and not error.stdout and not error.stderr:
            raise ProcessLookupError(
                errno.ESRCH, "missing process identity", pid
            ) from error
        raise
    if len(rows) != 1:
        raise ProcessLookupError(errno.ESRCH, "missing process identity", pid)
    fields = rows[0].split()
    if len(fields) != 4:
        raise InspectionUnavailable(f"incomplete process identity for PID {pid}")
    number, effective, real = (int(value) for value in fields[:3])
    if (
        number != pid
        or fields[3].startswith((b"Z", b"X"))
        or os.geteuid() not in (effective, real)
    ):
        raise InspectionUnavailable(f"process ownership changed for PID {pid}")
    return effective, real


def _darwin_reader(owned: set[int]) -> Callable[[int], ProcessEvidence | None]:
    output = _command("lsof", "-nP", "-a", "-u", str(os.geteuid()), "-F0puftn")
    paths = darwin_open_paths(output, owned)
    arguments = _darwin_arguments()

    def evidence(pid: int) -> ProcessEvidence:
        entries = paths.get(pid, ())
        cwd = next((path for descriptor, path in entries if descriptor == b"cwd"), None)
        if cwd is None:
            identity = _darwin_process_identity(pid)
            try:
                targeted = _command("lsof", "-nP", "-a", "-p", str(pid), "-F0puftn")
            except subprocess.CalledProcessError as error:
                if error.returncode == 1 and not error.stdout and not error.stderr:
                    raise ProcessLookupError(
                        errno.ESRCH, "no targeted lsof output", pid
                    ) from error
                raise
            entries = darwin_open_paths(
                targeted, {pid}, effective_uids={pid: identity[0]}
            ).get(pid, ())
            cwd = next(
                (path for descriptor, path in entries if descriptor == b"cwd"), None
            )
            if cwd is None:
                raise ProcessLookupError(errno.ESRCH, "no cwd in targeted lsof", pid)
            argv = arguments(pid)
            if _darwin_process_identity(pid) != identity:
                raise InspectionUnavailable(f"process ownership changed for PID {pid}")
        else:
            argv = arguments(pid)
        return ProcessEvidence(
            cwd,
            argv,
            tuple(path for descriptor, path in entries if descriptor != b"cwd"),
        )

    return evidence


def owned_process_evidence(
    *, held_directory: tuple[int, Path] | None = None
) -> Iterator[ProcessEvidence]:
    """Check processes owned by the caller; inability to inspect a live PID fails closed."""
    try:
        owned = _owned_pids()
        if sys.platform == "darwin":
            try:
                read = _darwin_reader(owned)
            except _IncompleteDarwinFiles:
                # A descriptor can close between the process and lsof snapshots.
                # Retry once with new ownership and descriptor evidence.
                owned = _owned_pids()
                read = _darwin_reader(owned)
        elif sys.platform == "linux":
            if not Path("/proc/self/fd").is_dir():
                raise InspectionUnavailable(
                    "process inspection is unavailable: Linux procfs is missing"
                )
            read = _linux_evidence
        else:
            raise InspectionUnavailable(
                f"process inspection is unavailable on {sys.platform}"
            )
        current = os.getpid()
        for pid in sorted(owned):
            try:
                evidence = read(pid)
            except OSError as error:
                if pid in _owned_pids():
                    raise InspectionUnavailable(
                        f"process inspection is unavailable for live PID {pid}: {error.strerror}"
                    ) from error
                continue
            if evidence is not None:
                # The cleanup command itself can name the selected run. Its
                # actual cwd and open files still count as use.
                if pid == current:
                    opened = list(evidence.open_paths)
                    if held_directory is not None:
                        fd, directory = held_directory
                        if (
                            not os.path.samestat(os.fstat(fd), directory.stat())
                            or not directory.is_dir()
                        ):
                            raise InspectionUnavailable(
                                "retirement lock directory changed"
                            )
                        # Exclude one occurrence for our directory lease only.
                        # A second descriptor, cwd or any other PID still blocks.
                        opened.remove(directory)
                    yield ProcessEvidence(evidence.cwd, (), tuple(opened))
                else:
                    yield evidence
    except InspectionUnavailable:
        raise
    except (OSError, subprocess.SubprocessError, ValueError, struct.error) as error:
        raise InspectionUnavailable(
            f"process inspection is unavailable: {error}"
        ) from error


def _argument_paths(process: ProcessEvidence) -> Iterator[Path]:
    for argument in process.arguments:
        option, equals, value = argument.partition("=")
        if equals and (option.startswith("-") or option.isidentifier()):
            argument = value
        if argument and not argument.startswith("-"):
            yield process.cwd / argument


def paths_in_use(
    scope: Path,
    processes: Iterable[ProcessEvidence] | None = None,
    *,
    held_directory: tuple[int, Path] | None = None,
) -> tuple[str, ...]:
    """Return paths under scope, resolving aliases and cwd-relative arguments."""
    scope = scope.resolve(strict=True)
    used: set[str] = set()
    seen: set[Path] = set()
    if processes is None:
        processes = (
            owned_process_evidence()
            if held_directory is None
            else owned_process_evidence(held_directory=held_directory)
        )
    for process in processes:
        for path in (process.cwd, *process.open_paths, *_argument_paths(process)):
            if path in seen or not path.is_absolute():
                continue
            seen.add(path)
            # procfs annotates an open but removed pathname.
            path = Path(str(path).removesuffix(" (deleted)"))
            try:
                resolved = path.resolve()
            except (OSError, RuntimeError):
                # The kernel may report a lexical pathname past an inaccessible
                # parent. A literal match still protects it.
                resolved = path
            for candidate in (path, resolved):
                if ".." in candidate.parts:
                    continue
                if candidate.is_relative_to(scope):
                    relative = candidate.relative_to(scope).as_posix()
                    used.add("" if relative == "." else relative)
    return tuple(sorted(used))
