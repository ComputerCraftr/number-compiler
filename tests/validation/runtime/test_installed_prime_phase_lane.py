"""Verify the native prime lane against an independent installed oracle."""

from pathlib import Path

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture

pytestmark = pytest.mark.validation


def test_installed_prime_phase_lane() -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("prime_phase_lane_fixture.py"), "native"
    )
