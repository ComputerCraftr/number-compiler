"""Installed source, publication and refusal for the relative reflected cut."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture

pytestmark = pytest.mark.validation
_FIXTURE = Path(__file__).with_name("parent_relative_installed_fixture.py")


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
def test_installed_parent_relative_action(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(_FIXTURE, mode)


def test_installed_parent_relative_refuses_earlier_anchor() -> None:
    run_installed_wheel_fixture(_FIXTURE, "native", "earlier-anchor")


@pytest.mark.validation
@pytest.mark.exhaustive
def test_installed_bounded_parent_relative_cut() -> None:
    run_installed_wheel_fixture(_FIXTURE, "pure", "bounded-parent")


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_shared_and_hermite_bands(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(_FIXTURE, mode, "bands")


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_hermite_cli(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(_FIXTURE, mode, "hermite-cli")
