"""Normalize host identifiers used by installed-wheel test gates."""

from __future__ import annotations

import platform
from typing import NamedTuple


class HostPlatform(NamedTuple):
    system: str
    machine: str


def host_platform(
    system: str | None = None, machine: str | None = None
) -> HostPlatform:
    """Normalize equivalent names while leaving each test to choose its policy."""
    system_name = (platform.system() if system is None else system).casefold()
    machine_name = (platform.machine() if machine is None else machine).casefold()
    if system_name in {"darwin", "macos"}:
        system_name = "macos"
    if machine_name in {"arm64", "aarch64"}:
        machine_name = "arm64"
    elif machine_name in {"x86_64", "amd64"}:
        machine_name = "x86_64"
    return HostPlatform(system_name, machine_name)
