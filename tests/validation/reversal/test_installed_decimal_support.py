"""Verify real inverse support reuse and the long singleton bypass."""

from pathlib import Path

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
def test_installed_decimal_support() -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("decimal_support_fixture.py"), "native"
    )
