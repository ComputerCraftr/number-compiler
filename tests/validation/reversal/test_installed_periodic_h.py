"""Exercise the checked H-period proposal in both installed wheel modes."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_periodic_h(mode: Literal["native", "pure"]) -> None:
    fixture = Path(__file__).with_name("installed_native_periodic_h_fixture.py")
    run_installed_wheel_fixture(fixture, mode)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_periodic_h_motifs(mode: Literal["native", "pure"]) -> None:
    fixture = Path(__file__).with_name("installed_periodic_h_motifs_probe.py")
    run_installed_wheel_fixture(fixture, mode)
