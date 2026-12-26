"""Installed native admission and pure fallback for Q19's final quiet port."""

from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.host_platform import host_platform
from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_q19_final_quiet_installed(mode: Literal["native", "pure"]) -> None:
    edge_host = "supported" if host_platform() == ("macos", "arm64") else "unsupported"
    run_installed_wheel_fixture(
        Path(__file__).with_name("q19_final_quiet_fixture.py"), mode, edge_host
    )
