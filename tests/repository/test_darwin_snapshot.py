"""Darwin guard identity, fresh process groups, and invalid snapshots."""

import os
import subprocess
import sys
import time

import pytest

from devtools.checks import darwin_snapshot, process_guard


@pytest.mark.parametrize("table", (b"", bytes(647), bytes(648)))
def test_invalid_snapshot_never_authorizes_retirement(
    table: bytes, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(darwin_snapshot, "_read_table", lambda: table)
    with pytest.raises(OSError):
        tuple(darwin_snapshot.process_rows())


@pytest.mark.skipif(sys.platform != "darwin", reason="Darwin process table ABI")
def test_snapshot_binds_child_and_zombie_without_ps() -> None:
    with subprocess.Popen(
        ["/bin/cat"], stdin=subprocess.PIPE, start_new_session=True
    ) as child:
        assert child.stdin is not None
        initial = process_guard.process_snapshot()[child.pid]
        assert initial.ppid == os.getpid()
        assert initial.pgid == child.pid
        assert not initial.state.startswith("Z")
        child.stdin.close()
        deadline = time.monotonic() + 2
        while time.monotonic() < deadline:
            current = process_guard.process_snapshot()[child.pid]
            assert current.start_time == initial.start_time
            if current.state.startswith("Z"):
                break
            time.sleep(0.01)
        else:
            pytest.fail("unreaped child not observed as a zombie")
    assert child.pid not in process_guard.process_snapshot()
