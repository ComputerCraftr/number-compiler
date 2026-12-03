"""Fresh-wheel coverage for the source-owned five-reversal front."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_five_front_hermite(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("five_front_hermite_installed_fixture.py"), mode
    )
