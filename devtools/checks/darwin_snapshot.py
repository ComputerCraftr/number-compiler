"""Read Darwin's process table without launching a subprocess per sample."""

from __future__ import annotations

import ctypes
import errno
import os
import struct
import time
from collections.abc import Iterator

# Darwin LP64 <sys/sysctl.h> kinfo_proc. Read only p_starttime (timeval),
# p_stat, p_pid, e_ppid and e_pgid. Validate the layout against the calling
# process on every capture. An unknown ABI must never produce an empty table.
_ROW = struct.Struct("=qi24xB3xi516xii80x")
_STATES = {1: "I", 2: "R", 3: "S", 4: "T", 5: "Z"}
_MAX_BYTES = 64 * 1024 * 1024


def _read_table() -> bytes:
    # CTL_KERN, KERN_PROC, KERN_PROC_ALL
    mib = (ctypes.c_int * 4)(1, 14, 0, 0)
    sysctl = ctypes.CDLL(None, use_errno=True).sysctl
    sysctl.argtypes = (
        ctypes.POINTER(ctypes.c_int),
        ctypes.c_uint,
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.c_void_p,
        ctypes.c_size_t,
    )
    sysctl.restype = ctypes.c_int
    size = ctypes.c_size_t()
    for _ in range(3):
        if sysctl(mib, len(mib), None, ctypes.byref(size), None, 0):
            raise OSError(ctypes.get_errno(), "cannot size Darwin process table")
        size.value += 64 * _ROW.size
        if size.value > _MAX_BYTES:
            raise OSError("Darwin process table exceeds snapshot budget")
        data = ctypes.create_string_buffer(size.value)
        if not sysctl(mib, len(mib), data, ctypes.byref(size), None, 0):
            return data.raw[: size.value]
        code = ctypes.get_errno()
        if code != errno.ENOMEM:
            raise OSError(code, "cannot read Darwin process table")
    raise OSError("Darwin process table grew during every capture")


def process_rows() -> Iterator[tuple[int, int, int, str, str]]:
    started = time.monotonic()
    table = _read_table()
    if time.monotonic() - started >= 2:
        raise TimeoutError("Darwin process snapshot exceeded two seconds")
    if not table or len(table) % _ROW.size:
        raise OSError("incomplete Darwin process table")
    caller = os.getpid()
    seen: set[int] = set()
    for seconds, micros, state, pid, parent, group in _ROW.iter_unpack(table):
        if pid < 0 or pid in seen or state not in _STATES or not 0 <= micros < 1000000:
            raise OSError(f"invalid Darwin process identity {pid} {state} {micros}")
        if pid == caller and (parent != os.getppid() or group != os.getpgrp()):
            raise OSError("Darwin snapshot does not match caller")
        seen.add(pid)
        yield pid, parent, group, _STATES[state], f"{seconds}.{micros:06d}"
    if caller not in seen:
        raise OSError("Darwin snapshot omitted caller")
