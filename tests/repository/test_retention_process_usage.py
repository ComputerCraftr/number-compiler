"""Activity inspection preserves paths and fails closed on missing evidence."""

from __future__ import annotations

import errno
import os
import sys
from collections.abc import Callable
from pathlib import Path

import pytest

from devtools.maintenance import process_usage as usage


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
