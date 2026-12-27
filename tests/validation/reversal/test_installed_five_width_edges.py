"""The installed selected-width route reaches the real optional packet."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("enabled", ("off", "on"))
def test_installed_selected_width_edges(
    mode: Literal["native", "pure"], enabled: str
) -> None:
    fixture = Path(__file__).with_name("installed_five_width_edges_fixture.py")
    run_installed_wheel_fixture(fixture, mode, enabled)
