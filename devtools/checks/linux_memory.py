"""Fail-closed Linux process-footprint sampling during task teardown."""

from __future__ import annotations

import errno
import time
from collections.abc import Callable
from pathlib import Path

# Linux sets PF_EXITING before tearing down a task's address space.
_PF_EXITING = 0x00000004


def _exiting(task: Path) -> bool:
    try:
        stat = (task / "stat").read_text()
        close = stat.rfind(")")
        parts = stat[close + 1 :].split() if close >= 0 else []
        if not stat.startswith(f"{task.name} (") or len(parts) < 20:
            return False
        flags = int(parts[6])
        return 0 <= flags <= 0xFFFFFFFF and bool(flags & _PF_EXITING)
    except (OSError, ValueError):
        return False


def _last_thread_detached(leader: Path) -> bool:
    """Require affirmative exit and empty address-space evidence for both tasks."""
    try:
        tasks = leader / "task"
        members = set(tasks.iterdir())
        primary = tasks / leader.name
        if len(members) != 2 or primary not in members:
            return False
        for task in members:
            if not task.name.isdecimal() or not _exiting(task):
                return False
            rows = (task / "status").read_text().splitlines()
            fields = {p[0]: p[1] for row in rows if len(p := row.split()) > 1}
            if (
                fields.get("Tgid:") != leader.name
                or fields.get("Pid:") != task.name
                or fields.get("Threads:") != "2"
                or (task == primary and fields.get("State:") != "Z")
                or any(row.startswith(("VmRSS:", "VmSwap:")) for row in rows)
                or (task / "statm").read_text().split() != ["0"] * 7
            ):
                return False
        return set(tasks.iterdir()) == members
    except OSError:
        return False


def linux_memory_reader(attempts: int, retry_seconds: float) -> Callable[[int], int]:
    """Measure RSS and swap, checking task teardown when RSS is absent."""

    def linux(pid: int) -> int:
        for attempt in range(attempts):
            try:
                rows = Path(f"/proc/{pid}/status").read_text().splitlines()
            except FileNotFoundError:
                return 0
            values = {
                parts[0]: int(parts[1]) * 1024
                for row in rows
                if (parts := row.split()) and parts[0] in {"VmRSS:", "VmSwap:"}
            }
            if "VmRSS:" in values:
                return values["VmRSS:"] + values.get("VmSwap:", 0)
            fields = {
                parts[0]: parts[1] for row in rows if len(parts := row.split()) > 1
            }
            state = fields.get("State:", "")
            # A zombie thread-group leader can have live threads sharing its
            # address space. Check the final peer separately before accepting zero.
            if fields.get("Threads:") == "1":
                if state.startswith(("Z", "X", "x")):
                    return 0
                if _exiting(Path(f"/proc/{pid}")):
                    return 0
            elif (
                state == "Z"
                and fields.get("Threads:") == "2"
                and fields.get("Tgid:") == fields.get("Pid:") == str(pid)
                and "VmSwap:" not in values
                and _last_thread_detached(Path(f"/proc/{pid}"))
            ):
                return 0
            if attempt + 1 < attempts:
                time.sleep(retry_seconds)
        raise OSError(
            errno.EAGAIN, "child memory measurement temporarily unavailable", pid
        )

    return linux
