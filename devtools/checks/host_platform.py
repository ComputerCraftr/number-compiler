"""Normalize host identifiers used by installed-wheel test gates."""

from __future__ import annotations

import json
import platform
from typing import NamedTuple

from verified_tooling.host_lease.platforms import canonical_arch, canonical_os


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
    system_id = canonical_os(system_name)
    machine_id = canonical_arch(machine_name)
    # Keep the established receipt spelling and preserve unknown host names
    # for diagnostics. A normalized label alone never grants a capability.
    return HostPlatform(
        system_name if system_id == "unknown" else system_id,
        machine_name
        if machine_id == "unknown"
        else "arm64"
        if machine_id == "aarch64"
        else machine_id,
    )
