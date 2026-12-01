"""Exercise fixed-cut modular transport in both installed wheel variants."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_cf_temporal_band(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("cf_temporal_band_fixture.py"), mode
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_cf_whole_diagonal(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("cf_temporal_band_fixture.py"), mode, "diagonal"
    )
