"""Fresh wheels issue the initial source carry once for width demands."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_q19_width_uses_source_carry_once(
    mode: Literal["native", "pure"],
) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("q19_source_carry_fixture.py"), mode
    )
