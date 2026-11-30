"""Installed test host naming is independent of production dispatch."""

import pytest

from tests.support.host_platform import HostPlatform, host_platform


@pytest.mark.parametrize(
    ("system", "machine", "expected"),
    (
        ("Darwin", "arm64", HostPlatform("macos", "arm64")),
        ("macOS", "aarch64", HostPlatform("macos", "arm64")),
        ("Linux", "AMD64", HostPlatform("linux", "x86_64")),
        ("linux", "x86_64", HostPlatform("linux", "x86_64")),
        ("OtherOS", "riscv64", HostPlatform("otheros", "riscv64")),
    ),
)
def test_aliases(system: str, machine: str, expected: HostPlatform) -> None:
    assert host_platform(system, machine) == expected


def test_default_host_uses_current_environment(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr("platform.system", lambda: "Darwin")
    monkeypatch.setattr("platform.machine", lambda: "aarch64")
    assert host_platform() == HostPlatform("macos", "arm64")
