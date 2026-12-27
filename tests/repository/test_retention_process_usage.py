"""Activity inspection preserves paths and fails closed on missing evidence."""

from __future__ import annotations

import errno
import os
import sys
from collections.abc import Callable
from pathlib import Path

import pytest

from devtools.maintenance import process_usage as usage


def _process_pair() -> tuple[int, int, bytes]:
    pid = os.getpid()
    return pid, pid + 10_000, f"p{pid}\0u{os.geteuid()}\0\n".encode()


def test_darwin_open_paths_use_numeric_ownership_and_nul_fields(tmp_path: Path) -> None:
    cwd = tmp_path / "cwd with spaces"
    opened = tmp_path / "open file"
    owned = f"p42\0u{os.geteuid()}\0\n".encode()
    other = f"p43\0u{os.geteuid()}\0\n".encode()
    output = (
        owned
        + b"fcwd\0tDIR\0n"
        + os.fsencode(cwd)
        + b"\0\nf27\0tREG\0n"
        + os.fsencode(opened)
        + b"\0\nf0\0tPIPE\0n->1\0\n"
        + other
        + b"fcwd\0tDIR\0n/another run\0\n"
    )
    assert usage.darwin_open_paths(output, {42}) == {
        42: [(b"cwd", cwd), (b"27", opened)]
    }
    with pytest.raises(usage.InspectionUnavailable, match="unreported file path"):
        usage.darwin_open_paths(owned + b"f27\0tREG\0n(permission denied)\0\n", {42})
    wrong_user = f"p42\0u{os.geteuid() + 1}\0\n".encode()
    with pytest.raises(usage.InspectionUnavailable, match="lsof UID differs"):
        usage.darwin_open_paths(wrong_user, {42})


@pytest.mark.parametrize("recovered", [True, False])
def test_darwin_retries_a_changed_file_snapshot_once(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, recovered: bool
) -> None:
    owner = os.getpid()
    raced_pid = owner + 10_000
    owner_line = f"p{owner}\0u{os.geteuid()}\0\n".encode()
    raced_line = f"p{raced_pid}\0u{os.geteuid()}\0\n".encode()
    complete = owner_line + b"fcwd\0tDIR\0n" + os.fsencode(tmp_path) + b"\0\n"
    incomplete = complete + raced_line + b"f7\0tREG\0n(permission denied)\0\n"
    pids = iter(({owner, raced_pid}, {owner} if recovered else {owner, raced_pid}))
    snapshots = iter((incomplete, complete if recovered else incomplete))
    monkeypatch.setattr(sys, "platform", "darwin")
    monkeypatch.setattr(usage, "_owned_pids", lambda: next(pids))

    def lsof(*arguments: str) -> bytes:
        assert arguments[0] == "lsof"
        return next(snapshots)

    monkeypatch.setattr(usage, "_command", lsof)

    def arguments(_pid: int) -> tuple[str, ...]:
        return ()

    monkeypatch.setattr(usage, "_darwin_arguments", lambda: arguments)
    evidence = usage.owned_process_evidence()
    if recovered:
        assert tuple(evidence) == (usage.ProcessEvidence(tmp_path, (), ()),)
    else:
        with pytest.raises(usage.InspectionUnavailable, match="unreported file path"):
            next(evidence)
    assert not list(pids)
    assert not list(snapshots)


def test_missing_process_listing_fails_closed(monkeypatch: pytest.MonkeyPatch) -> None:
    def blocked(*_arguments: str) -> bytes:
        raise PermissionError(errno.EACCES, "ps denied")

    monkeypatch.setattr(usage, "_command", blocked)
    with pytest.raises(
        usage.InspectionUnavailable, match="inspection is unavailable.*ps denied"
    ):
        tuple(usage.owned_process_evidence())


@pytest.mark.parametrize("still_live", [True, False])
def test_descriptor_permission_error_requires_live_owner_check(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, still_live: bool
) -> None:
    own_pid = os.getpid()
    other_pid = own_pid + 10_000
    calls = 0

    def pids() -> set[int]:
        nonlocal calls
        calls += 1
        return {own_pid, other_pid} if calls == 1 or still_live else {own_pid}

    def read(pid: int) -> usage.ProcessEvidence:
        if pid == other_pid:
            raise PermissionError(errno.EACCES, "open files denied")
        return usage.ProcessEvidence(tmp_path, (), ())

    monkeypatch.setattr(usage, "_owned_pids", pids)
    if sys.platform == "darwin":

        def darwin(_owned: set[int]) -> Callable[[int], usage.ProcessEvidence]:
            return read

        monkeypatch.setattr(usage, "_darwin_reader", darwin)
    else:
        monkeypatch.setattr(usage, "_linux_evidence", read)
    if still_live:
        with pytest.raises(
            usage.InspectionUnavailable, match="live PID.*open files denied"
        ):
            tuple(usage.owned_process_evidence())
    else:
        assert tuple(usage.owned_process_evidence()) == (
            usage.ProcessEvidence(tmp_path, (), ()),
        )


def test_path_matching_excludes_siblings_and_resolves_relative_aliases(
    tmp_path: Path,
) -> None:
    run = tmp_path / "run"
    run.mkdir()
    sibling = tmp_path / "run-older"
    sibling.mkdir()
    alias = tmp_path / "run alias"
    alias.symlink_to(run)
    process = usage.ProcessEvidence(
        tmp_path,
        ("--output=./run alias/future log", str(run / ".." / sibling.name)),
        (sibling / "different log",),
    )
    assert usage.paths_in_use(run, (process,)) == ("future log",)


def test_darwin_mixed_uid_requires_complete_targeted_evidence(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    current = os.getpid()
    other = current + 10_000
    scope = tmp_path / "candidate"
    scope.mkdir()
    alias = tmp_path / "alias"
    alias.symlink_to(scope)
    current_row = f"p{current}\0u{os.geteuid()}\0\n".encode()
    root_row = f"p{other}\0u0\0\n".encode()
    owner_output = current_row + b"fcwd\0tDIR\0n" + os.fsencode(tmp_path) + b"\0\n"
    targeted = (
        root_row
        + b"fcwd\0tDIR\0n"
        + os.fsencode(tmp_path)
        + b"\0\nf7\0tREG\0n"
        + os.fsencode(alias / "open.log")
        + b"\0\n"
    )
    monkeypatch.setattr(sys, "platform", "darwin")
    monkeypatch.setattr(usage, "_owned_pids", lambda: {current, other})

    def command(*args: str) -> bytes:
        if args[0] == "ps":
            return f"{other} 0 {os.geteuid()} S\n".encode()
        if "-p" in args:
            return targeted
        return owner_output

    monkeypatch.setattr(usage, "_command", command)

    def relative_argument(_pid: int) -> tuple[str, ...]:
        return ("--work=./alias/future",)

    monkeypatch.setattr(usage, "_darwin_arguments", lambda: relative_argument)
    processes = tuple(usage.owned_process_evidence())
    assert usage.paths_in_use(scope, processes) == ("future", "open.log")


@pytest.mark.parametrize("failure", ("nofd", "no_cwd", "wrong_uid", "argv", "changed"))
def test_darwin_targeted_incomplete_or_changed_pid_still_fails_closed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, failure: str
) -> None:
    current, other, own = _process_pair()
    first = f"p{other}\0u{0 if failure != 'wrong_uid' else 1}\0\n".encode()
    cwd = b"fcwd\0tDIR\0n" + os.fsencode(tmp_path) + b"\0\n"
    targeted = first + (
        b"fNOFD\0tREG\0n(permission denied)\0\n"
        if failure == "nofd"
        else b""
        if failure == "no_cwd"
        else cwd
    )
    identities = 0
    monkeypatch.setattr(sys, "platform", "darwin")
    monkeypatch.setattr(usage, "_owned_pids", lambda: {current, other})

    def command(*args: str) -> bytes:
        nonlocal identities
        if args[0] == "ps":
            identities += 1
            uid = 1 if failure == "changed" and identities > 1 else 0
            return f"{other} {uid} {os.geteuid()} S\n".encode()
        return targeted if "-p" in args else own + cwd

    def arguments(pid: int) -> tuple[str, ...]:
        if pid == other and failure == "argv":
            raise PermissionError(errno.EACCES, "arguments denied")
        return ()

    monkeypatch.setattr(usage, "_command", command)
    monkeypatch.setattr(usage, "_darwin_arguments", lambda: arguments)
    with pytest.raises(usage.InspectionUnavailable):
        tuple(usage.owned_process_evidence())


@pytest.mark.parametrize("which", ("identity", "files"))
def test_targeted_process_exit_requires_fresh_owner_check(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, which: str
) -> None:
    import subprocess

    current, other, own = _process_pair()
    cwd = b"fcwd\0tDIR\0n" + os.fsencode(tmp_path) + b"\0\n"
    snapshots = iter(({current, other}, {current}))
    monkeypatch.setattr(sys, "platform", "darwin")
    monkeypatch.setattr(usage, "_owned_pids", lambda: next(snapshots))

    def command(*args: str) -> bytes:
        if args[0] == "ps":
            if which == "identity":
                raise subprocess.CalledProcessError(1, args, output=b"", stderr=b"")
            return f"{other} 0 {os.geteuid()} S\n".encode()
        if "-p" in args:
            raise subprocess.CalledProcessError(1, args, output=b"", stderr=b"")
        return own + cwd

    monkeypatch.setattr(usage, "_command", command)

    def no_arguments(_pid: int) -> tuple[str, ...]:
        return ()

    monkeypatch.setattr(usage, "_darwin_arguments", lambda: no_arguments)
    assert tuple(usage.owned_process_evidence()) == (
        usage.ProcessEvidence(tmp_path, (), ()),
    )
    assert not list(snapshots)
