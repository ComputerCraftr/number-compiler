"""Authenticated local Isabelle Bash.Process groups for the Darwin watchdog."""

from __future__ import annotations

import ctypes
import os
import secrets
import shlex
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import TypeVar

from devtools.darwin_isabelle_worker import (
    BOOTSTRAP_ENV,
    SOCKET_ENV,
    TOKEN_ENV,
    WRAPPER_ENV,
)

_WORKER = Path(__file__).resolve().parents[1] / "darwin_isabelle_worker.py"
_SnapshotRow = TypeVar("_SnapshotRow")
_PROC_PIDTBSDINFO = 3  # sys/proc_info.h
_SOL_LOCAL = 0  # sys/un.h
_LOCAL_PEERPID = 2


class DarwinIsabelleLaunchError(RuntimeError):
    def __init__(self, message: str, *, started: bool) -> None:
        super().__init__(message)
        self.started = started


class _BSDInfo(ctypes.Structure):
    _fields_ = [
        ("flags", ctypes.c_uint32),
        ("status", ctypes.c_uint32),
        ("xstatus", ctypes.c_uint32),
        ("pid", ctypes.c_uint32),
        ("ppid", ctypes.c_uint32),
        ("uid", ctypes.c_uint32),
        ("gid", ctypes.c_uint32),
        ("ruid", ctypes.c_uint32),
        ("rgid", ctypes.c_uint32),
        ("svuid", ctypes.c_uint32),
        ("svgid", ctypes.c_uint32),
        ("reserved", ctypes.c_uint32),
        ("comm", ctypes.c_char * 16),
        ("name", ctypes.c_char * 32),
        ("nfiles", ctypes.c_uint32),
        ("pgid", ctypes.c_uint32),
        ("jobc", ctypes.c_uint32),
        ("tdev", ctypes.c_uint32),
        ("tpgid", ctypes.c_uint32),
        ("nice", ctypes.c_int32),
        ("start_sec", ctypes.c_uint64),
        ("start_usec", ctypes.c_uint64),
    ]


@dataclass(frozen=True, slots=True)
class _Identity:
    pid: int
    ppid: int
    pgid: int
    started: tuple[int, int]


def _identity(pid: int) -> _Identity:
    lib = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)
    proc = lib.proc_pidinfo
    proc.argtypes = (
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_uint64,
        ctypes.c_void_p,
        ctypes.c_int,
    )
    proc.restype = ctypes.c_int
    info = _BSDInfo()
    size = proc(pid, _PROC_PIDTBSDINFO, 0, ctypes.byref(info), ctypes.sizeof(info))
    if size != ctypes.sizeof(info) or info.pid != pid:
        raise ProcessLookupError(f"cannot authenticate Darwin process {pid}")
    return _Identity(pid, info.ppid, info.pgid, (info.start_sec, info.start_usec))


def _same(a: _Identity, b: _Identity) -> bool:
    return a.pid == b.pid and a.started == b.started


@dataclass(slots=True)
class _Group:
    anchor: _Identity
    channel: socket.socket

    def send_signal_request(self, request: bytes, deadline: float) -> None:
        live = _identity(self.anchor.pid)
        if not _same(live, self.anchor) or live.pgid != self.anchor.pgid:
            raise RuntimeError("authenticated Isabelle anchor was lost")
        self.channel.settimeout(max(0.001, deadline - time.monotonic()))
        self.channel.sendall(request)


class DarwinIsabelleContainment:
    """Register the official launch peer and pin its local Bash session groups.

    A bootstrap blocks every registered group before its first command until a
    live same-group anchor and its launcher have been authenticated. The anchor
    keeps the group identity live if its leader exits between watchdog samples.
    """

    def __init__(self) -> None:
        # Darwin's Unix socket address is limited to 104 bytes. A caller's
        # temporary directory can exceed that after worker isolation.
        self.directory = tempfile.TemporaryDirectory(prefix="nc-isabelle-", dir="/tmp")
        root = Path(self.directory.name)
        self.socket_path = str(root / "s")
        self.token = secrets.token_hex(32)
        self.listener = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.listener.bind(self.socket_path)
        self.listener.listen(32)
        self.listener.settimeout(0.1)
        self.groups: dict[int, _Group] = {}
        self.retired_anchors: dict[int, _Identity] = {}
        self.launchers: dict[int, tuple[_Identity, socket.socket]] = {}
        self.lock = threading.RLock()
        self.root_ready = threading.Event()
        self.stop = threading.Event()
        self.root: _Identity | None = None
        self.setup_process: _Identity | None = None
        self.failed: str | None = None
        self._relay_failure: str | None = None
        self.initialized = False
        self.registered = 0
        self.wrapper = root / "bash-process"
        self.bootstrap = root / "bash-env"
        worker = str(_WORKER)
        python = sys.executable
        self.wrapper.write_text(
            "#!/bin/sh\n"
            f'exec {shlex.quote(python)} -I -B {shlex.quote(worker)} launch "$@"\n'
        )
        self.wrapper.chmod(0o700)
        self.bootstrap.write_text(
            'if [ -n "$NC_DARWIN_ISABELLE_OLD_BASH_ENV" ]; then\n'
            '  source "$NC_DARWIN_ISABELLE_OLD_BASH_ENV" || exit 125\n'
            "fi\n"
            f"{shlex.quote(python)} -I -B {shlex.quote(worker)} bootstrap || exit 125\n"
            'if [ -n "$NC_DARWIN_ISABELLE_OLD_BASH_ENV" ]; then\n'
            '  export BASH_ENV="$NC_DARWIN_ISABELLE_OLD_BASH_ENV"\n'
            "else\n"
            "  unset BASH_ENV\n"
            "fi\n"
        )
        self.thread = threading.Thread(target=self._serve, daemon=True)
        self.thread.start()

    def command(
        self, command: tuple[str, ...], environment: dict[str, str]
    ) -> tuple[str, ...]:
        if len(command) < 2 or Path(command[0]).name != "isabelle":
            raise ValueError("unsupported Darwin Isabelle build entry")
        if command[1] != "env":
            command = (command[0], "env", *command)
        try:
            index = command.index(command[0], 2)
        except ValueError as error:
            raise ValueError("missing Isabelle env entry") from error
        environment.update(
            {
                SOCKET_ENV: self.socket_path,
                TOKEN_ENV: self.token,
                WRAPPER_ENV: str(self.wrapper),
                BOOTSTRAP_ENV: str(self.bootstrap),
            }
        )
        return (
            *command[:index],
            sys.executable,
            "-I",
            "-B",
            str(_WORKER),
            "setup",
            *command[index:],
        )

    def bind(self, pid: int) -> None:
        self.root = _identity(pid)
        self.root_ready.set()

    def _descendant(self, peer: _Identity) -> bool:
        if not self.root_ready.wait(5) or self.root is None:
            return False
        current = peer
        for _ in range(128):
            if _same(current, self.root):
                return True
            if current.ppid <= 1:
                return False
            current = _identity(current.ppid)
        return False

    def _receive(self, channel: socket.socket) -> tuple[bytes, _Identity]:
        channel.settimeout(2)
        payload = b""
        while not payload.endswith(b"\n") and len(payload) <= 66:
            block = channel.recv(67 - len(payload))
            if not block:
                break
            payload += block
        if len(payload) != 66 or not secrets.compare_digest(
            payload[1:-1], self.token.encode("ascii")
        ):
            raise PermissionError("untrusted Isabelle registration")
        peer_pid = channel.getsockopt(_SOL_LOCAL, _LOCAL_PEERPID)
        return payload[:1], _identity(peer_pid)

    def _admit(self, channel: socket.socket) -> bool:
        role, peer = self._receive(channel)
        with self.lock:
            if role in (b"S", b"L"):
                if not self._descendant(peer):
                    raise ValueError("Isabelle launcher is outside the guarded tree")
                if role == b"S":
                    if self.setup_process is not None:
                        raise ValueError("duplicate Isabelle initialization")
                    self.setup_process = peer
                else:
                    if len(self.launchers) >= 512:
                        raise ValueError("too many pending Isabelle launchers")
                    self.launchers[peer.pid] = (peer, channel)
                channel.sendall(b"1")
                return role == b"L"
            if role == b"R":
                parent = _identity(peer.ppid)
                if (
                    self.root is None
                    or self.setup_process is None
                    or not _same(parent, self.setup_process)
                    or peer.pgid != self.root.pid
                    or os.getsid(peer.pid) != self.root.pid
                    or self.root.pid in self.groups
                ):
                    raise ValueError("Isabelle root anchor has another owner")
                self.groups[self.root.pid] = _Group(peer, channel)
                self.initialized = True
                channel.sendall(b"1")
                return True
            if role != b"A":
                raise ValueError("unknown Isabelle registration")
            helper = _identity(peer.ppid)
            leader = _identity(helper.ppid)
            if (
                peer.pgid != leader.pid
                or leader.pgid != leader.pid
                or os.getsid(leader.pid) != leader.pid
            ):
                raise ValueError("Isabelle anchor has another session")
            parent = _identity(leader.ppid)
            launcher = self.launchers.get(parent.pid)
            if launcher is None:
                parent = _identity(parent.ppid)
                launcher = self.launchers.get(parent.pid)
            if launcher is None or not _same(launcher[0], parent):
                raise ValueError("Isabelle session has no live authenticated launcher")
            if leader.pid in self.groups:
                raise ValueError("duplicate Isabelle session registration")
            if len(self.groups) >= 512:
                raise ValueError("too many active Isabelle sessions")
            self.groups[leader.pid] = _Group(peer, channel)
            self.registered += 1
            channel.sendall(b"1")
            # Cleanup now belongs to the published anchor. A failed reply to
            # the launcher still fails the run.
            del self.launchers[parent.pid]
            with launcher[1] as relay:
                try:
                    relay.sendall(f"G{leader.pid}\n".encode("ascii"))
                except OSError as error:
                    self._relay_failure = f"Isabelle group relay failed: {error}"
            return True

    def _serve(self) -> None:
        while not self.stop.is_set():
            try:
                channel, _ = self.listener.accept()
            except TimeoutError:
                continue
            except OSError:
                return
            retained = False
            try:
                retained = self._admit(channel)
            except (OSError, ValueError, PermissionError) as error:
                with self.lock:
                    self.failed = str(error)
                    retained = any(
                        group.channel is channel for group in self.groups.values()
                    )
                if not retained:
                    try:
                        channel.sendall(b"0")
                    except OSError:
                        pass
            finally:
                if not retained:
                    with self.lock:
                        retained = any(
                            group.channel is channel for group in self.groups.values()
                        )
                if not retained:
                    channel.close()

    def members(self, snapshot: Mapping[int, object]) -> tuple[int, ...]:
        """Capture only groups pinned by an exact still-live anchor."""
        with self.lock:
            failure = self.failed or self._relay_failure
            if failure:
                raise RuntimeError(failure)
            members: list[int] = []
            for group_id, group in tuple(self.groups.items()):
                live = _identity(group.anchor.pid)
                if (
                    not _same(live, group.anchor)
                    or live.pgid != group_id
                    or os.getsid(live.pid) != group_id
                ):
                    raise RuntimeError("authenticated Isabelle anchor was lost")
                pids = [
                    pid
                    for pid, item in snapshot.items()
                    if getattr(item, "pgid", None) == group_id
                    and not str(getattr(item, "state", "")).startswith("Z")
                ]
                if group.anchor.pid not in pids:
                    raise RuntimeError(
                        "authenticated Isabelle anchor is not in the snapshot"
                    )
                if pids == [group.anchor.pid]:
                    group.channel.sendall(b"C")
                    group.channel.close()
                    del self.groups[group_id]
                    self.retired_anchors[group.anchor.pid] = group.anchor
                else:
                    members.extend(pids)
            for pid, identity in self.retired_anchors.items():
                current = snapshot.get(pid)
                if current is None or str(getattr(current, "state", "")).startswith(
                    "Z"
                ):
                    continue
                try:
                    if _same(identity, _identity(pid)):
                        members.append(pid)
                except ProcessLookupError:
                    pass
            return tuple(members)

    def capture(
        self, reader: Callable[[], Mapping[int, _SnapshotRow]]
    ) -> tuple[Mapping[int, _SnapshotRow], tuple[int, ...]]:
        """Serialize process snapshots with publication of new session anchors."""
        with self.lock:
            snapshot = reader()
            self.retired_anchors = {
                pid: identity
                for pid, identity in self.retired_anchors.items()
                if pid in snapshot
            }
            return snapshot, self.members(snapshot)

    def _stop_listener(self) -> None:
        self.stop.set()
        self.listener.close()
        self.thread.join(timeout=3)
        if self.thread.is_alive():
            raise RuntimeError("Isabelle registration listener did not stop")

    def is_anchor(self, pid: int) -> bool:
        with self.lock:
            identity = next(
                (
                    group.anchor
                    for group in self.groups.values()
                    if group.anchor.pid == pid
                ),
                self.retired_anchors.get(pid),
            )
            if identity is None:
                return False
            try:
                return _same(identity, _identity(pid))
            except ProcessLookupError:
                return True

    def terminate(self, reader: Callable[[], Mapping[int, object]]) -> str | None:
        """Verify group cleanup and return any independently failed relay reply."""
        try:
            return self._terminate(reader)
        finally:
            self.close()

    def _terminate(self, reader: Callable[[], Mapping[int, object]]) -> str | None:
        self._stop_listener()
        with self.lock:
            errors = [self.failed] if self.failed else []
            group_ids = tuple(self.groups)
            sent: list[_Group] = []
            termination_deadline = time.monotonic() + 0.5
            for group in self.groups.values():
                try:
                    group.send_signal_request(b"T", termination_deadline)
                    sent.append(group)
                except (OSError, RuntimeError) as error:
                    errors.append(str(error))
            acknowledgement_deadline = time.monotonic() + 0.2
            for group in sent:
                try:
                    group.channel.settimeout(
                        max(0.001, acknowledgement_deadline - time.monotonic())
                    )
                    if group.channel.recv(1) != b"1":
                        raise RuntimeError(
                            "Isabelle group did not acknowledge termination"
                        )
                except (OSError, RuntimeError) as error:
                    errors.append(str(error))
            kill_deadline = time.monotonic() + 0.5
            for group in self.groups.values():
                try:
                    group.send_signal_request(b"K", kill_deadline)
                except (OSError, RuntimeError) as error:
                    errors.append(str(error))
            for group in self.groups.values():
                group.channel.close()
            self.groups.clear()
            deadline = time.monotonic() + 2
            while group_ids or self.retired_anchors:
                snapshot = reader()
                live_groups = {
                    getattr(item, "pgid", None)
                    for item in snapshot.values()
                    if not str(getattr(item, "state", "")).startswith("Z")
                }
                retired_live: list[int] = []
                for pid, identity in self.retired_anchors.items():
                    item = snapshot.get(pid)
                    if item is None or str(getattr(item, "state", "")).startswith("Z"):
                        continue
                    try:
                        if _same(identity, _identity(pid)):
                            retired_live.append(pid)
                    except ProcessLookupError:
                        pass
                if not live_groups.intersection(group_ids) and not retired_live:
                    break
                if time.monotonic() >= deadline:
                    errors.append(
                        "authenticated Isabelle group still live after termination"
                    )
                    break
                time.sleep(0.02)
            if not self.initialized:
                errors.append("Isabelle initialization was not authenticated")
            if self.launchers:
                errors.append("an Isabelle launcher has no authenticated session")
            if errors:
                raise RuntimeError("; ".join(errors))
            return self._relay_failure

    def close(self) -> None:
        self._stop_listener()
        for group in self.groups.values():
            group.channel.close()
        self.groups.clear()
        for _identity_record, channel in self.launchers.values():
            channel.close()
        self.launchers.clear()
        self.directory.cleanup()


def launch(
    command: tuple[str, ...], cwd: Path | None, environment: dict[str, str]
) -> tuple[subprocess.Popen[bytes], DarwinIsabelleContainment]:
    """Launch only after installing the private local registration boundary."""
    containment = DarwinIsabelleContainment()
    child: subprocess.Popen[bytes] | None = None
    try:
        adapted = containment.command(command, environment)
        child = subprocess.Popen(
            adapted,
            cwd=cwd,
            env=environment,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        containment.bind(child.pid)
        return child, containment
    except Exception as error:
        if child is not None:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait(timeout=2)
        containment.close()
        raise DarwinIsabelleLaunchError(
            str(error), started=child is not None
        ) from error
