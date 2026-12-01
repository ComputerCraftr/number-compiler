"""Run the defect source guards through the native and pure installed wheels."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_reflected_defect_source(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("reflected_defect_installed_fixture.py"), mode
    )
