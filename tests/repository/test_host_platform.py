"""Installed test host naming is independent of production dispatch."""

from unittest.mock import Mock

import pytest

from devtools.checks import pytest_policy
from devtools.checks.host_platform import DARWIN_PEER_TESTS, HostPlatform, host_platform


@pytest.mark.parametrize(
    ("system", "machine", "expected"),
    (
        ("Darwin", "arm64", HostPlatform("macos", "arm64")),
        ("macOS", "aarch64", HostPlatform("macos", "arm64")),
        ("Linux", "AMD64", HostPlatform("linux", "x86_64")),
        ("linux", "x86_64", HostPlatform("linux", "x86_64")),
        ("ubuntu-24.04", "x64", HostPlatform("linux", "x86_64")),
        ("Darwin25", "arm64", HostPlatform("macos", "arm64")),
        ("OtherOS", "riscv64", HostPlatform("otheros", "riscv64")),
    ),
)
def test_aliases(system: str, machine: str, expected: HostPlatform) -> None:
    assert host_platform(system, machine) == expected


def test_default_host_uses_current_environment(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr("platform.system", lambda: "Darwin")
    monkeypatch.setattr("platform.machine", lambda: "aarch64")
    assert host_platform() == HostPlatform("macos", "arm64")


@pytest.mark.parametrize(
    ("system", "machine", "peer", "extended", "cones"),
    (
        ("Linux", "AMD64", False, False, False),
        ("Linux", "aarch64", False, True, False),
        ("Darwin", "arm64", True, True, True),
        ("Darwin", "x86_64", True, False, False),
    ),
)
def test_host_collection_keeps_fallback_and_native_requirements(
    monkeypatch: pytest.MonkeyPatch,
    system: str,
    machine: str,
    peer: bool,
    extended: bool,
    cones: bool,
) -> None:
    host = host_platform(system, machine)
    assert host.extended_root is extended
    assert host.darwin_arm is cones
    monkeypatch.setattr(pytest_policy, "host_platform", lambda: host)

    def node(path: str) -> Mock:
        item = Mock(nodeid=path + "::test_case")
        item.get_closest_marker.return_value = None
        return item

    guard = node(DARWIN_PEER_TESTS)
    portable = node("tests/repository/test_darwin_snapshot.py")
    required = node("tests/validation/reversal/test_installed_double_root_dispatch.py")

    def marker(name: str) -> bool | None:
        return True if name == "requires_native" else None

    required.get_closest_marker.side_effect = marker
    items: list[pytest.Item] = [guard, portable, required]
    pytest_policy.pytest_collection_modifyitems(items)
    if peer:
        assert items == [guard, portable, required]
        guard.config.hook.pytest_deselected.assert_not_called()
    else:
        assert items == [portable, required]
        guard.config.hook.pytest_deselected.assert_called_once_with(items=[guard])
