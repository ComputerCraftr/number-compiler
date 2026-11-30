"""The exact CF checkpoint dispatch is owned by the installed wheel."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_batch_checkpoint_default(mode: str) -> None:
    variable = (
        "NUMBER_COMPILER_INSTALLED_PYTHON"
        if mode == "native"
        else "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"
    )
    python = os.environ.get(variable)
    if python is None:
        pytest.skip(f"requires the installed {mode} wheel")
    subprocess.run(
        fixture_command(
            python, Path(__file__).with_name("native_cf_batch_default_fixture.py"), mode
        ),
        env=installed_environment(),
        check=True,
        timeout=30,
    )
