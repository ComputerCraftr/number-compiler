"""Installed pure and native wheels enforce the physical constant-run seam."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_constant_run_source_owner(mode: Literal["pure", "native"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("constant_run_installed_fixture.py"), mode
    )
