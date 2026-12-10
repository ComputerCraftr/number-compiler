"""Installed C0 point acquisition uses the same bounded native/pure contract."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize(
    "mode",
    (
        "native",
        pytest.param(
            "pure",
            marks=(pytest.mark.exhaustive, pytest.mark.explicit_exhaustive),
        ),
    ),
)
def test_installed_c0_pointed_aperture(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("c0_pointed_aperture_fixture.py"), mode
    )


@pytest.mark.validation
@pytest.mark.exhaustive
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_bounded_c0_pointed_aperture(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("c0_pointed_aperture_fixture.py"), mode, "bounded"
    )
