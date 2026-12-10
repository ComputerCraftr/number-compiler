"""Fail-closed Linux process-footprint sampling during task teardown."""

from __future__ import annotations

import errno
import time
from collections.abc import Callable
from pathlib import Path

# Linux sets PF_EXITING before tearing down a task's address space.
_PF_EXITING = 0x00000004


def linux_memory_reader(attempts: int, retry_seconds: float) -> Callable[[int], int]:
    """Measure RSS and swap, permitting only a single-threaded exiting task."""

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
            # address space. Refuse to guess until only the leader remains.
            if fields.get("Threads:") == "1":
                if state.startswith(("Z", "X", "x")):
                    return 0
                try:
                    stat = Path(f"/proc/{pid}/stat").read_text()
                    close = stat.rfind(")")
                    parts = stat[close + 1 :].split() if close >= 0 else []
                    flags = (
                        int(parts[6])
                        if stat.startswith(f"{pid} (") and len(parts) >= 20
                        else 0
                    )
                except (OSError, ValueError):
                    flags = 0
                if 0 <= flags <= 0xFFFFFFFF and flags & _PF_EXITING:
                    return 0
            if attempt + 1 < attempts:
                time.sleep(retry_seconds)
        raise OSError(
            errno.EAGAIN, "child memory measurement temporarily unavailable", pid
        )

    return linux
