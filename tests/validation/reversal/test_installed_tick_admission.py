"""Exercise odd tick admission through both installed console entry points."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_tick_admission(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("installed_tick_admission.py"), mode
    )
