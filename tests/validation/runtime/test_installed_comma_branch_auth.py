"""Authenticate branch source data inside fresh installed wheels."""

import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_comma_branch_authentication_and_cold_work(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    fixture = Path(__file__).with_name("comma_branches_auth_installed_fixture.py")
    result = subprocess.run(
        fixture_command(interpreter, fixture),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=30,
    )
    assert (
        result.stdout.strip() == "authenticated branch work and mutation guards passed"
    )
