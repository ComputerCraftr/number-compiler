"""Exercise actual installed native and pure fixed-marker boundaries."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_marked_native_boundary(mode: Literal["native", "pure"]) -> None:
    fixture = Path(__file__).with_name("installed_marked_native_fixture.py")
    run_installed_wheel_fixture(fixture, mode)
