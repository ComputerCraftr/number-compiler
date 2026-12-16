"""Check C0 native refusal and retry through a fresh wheel."""

from pathlib import Path

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
def test_installed_diagonal_refusal() -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("diagonal_refusal_fixture.py"), "native"
    )
