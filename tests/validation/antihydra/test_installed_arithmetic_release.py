"""Installed Antihydra source and arithmetic contract controls."""

from pathlib import Path

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture

pytestmark = pytest.mark.validation


def test_installed_arithmetic_contract_and_cli() -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("antihydra_arithmetic_installed_fixture.py"), "pure"
    )
