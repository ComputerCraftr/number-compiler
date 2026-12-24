"""Shared native Darwin sysctl ABI for process inspection."""

import ctypes
from collections.abc import Callable


def process_sysctl() -> Callable[..., int]:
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
    return sysctl
