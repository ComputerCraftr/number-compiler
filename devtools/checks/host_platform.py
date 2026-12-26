"""Normalize host identifiers used by installed-wheel test gates."""

from __future__ import annotations

import json
import platform
from typing import NamedTuple


class HostPlatform(NamedTuple):
    system: str
    machine: str

    @property
    def extended_root(self) -> bool:
        return self.machine == "arm64"

    @property
    def darwin_arm(self) -> bool:
        return self.system == "macos" and self.machine == "arm64"

    def eligible(self, nodeid: str) -> bool:
        """Only local Isabelle containment needs Darwin kernel peer identity."""
        return self.system == "macos" or nodeid.partition("::")[0] != DARWIN_PEER_TESTS

    def manifest(self) -> str:
        return json.dumps(
            dict(
                system=self.system,
                machine=self.machine,
                darwin_peer=self.system == "macos",
                linux_subreaper=self.system == "linux",
                extended_root=self.extended_root,
                mixed_adic_cones=self.darwin_arm,
            ),
            sort_keys=True,
        )


DARWIN_PEER_TESTS = "tests/repository/test_darwin_isabelle_guard.py"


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
