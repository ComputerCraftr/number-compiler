"""Run the same public tile smoke on the installed ARM64 and pure wheels."""

import os
import subprocess
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command


@pytest.mark.validation
@pytest.mark.parametrize(
    "variable",
    ("NUMBER_COMPILER_INSTALLED_PYTHON", "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"),
)
def test_installed_collatz_tile_has_no_legacy_runtime(variable: str) -> None:
    python = os.environ.get(variable)
    if python is None:
        pytest.skip("requires the matching installed wheel")
    fixture = Path(__file__).with_name("collatz_tile_installed_fixture.py")
    subprocess.run(
        fixture_command(python, fixture),
        env=installed_environment(),
        check=True,
        timeout=20,
    )
