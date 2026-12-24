"""Installed CLI windows retain source valuation for exact pi offsets."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    find_installed_interpreter,
)

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_pi_radix_windows(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    env = installed_environment()
    env["NUMBER_COMPILER_EXPERIMENTAL_OPEN_H"] = "1"
    for family, radix, expected in (
        ("2rev10", 10, 492),
        ("5rev10", 10, 2533),
        ("2rev6", 6, 60),
        ("3rev6", 6, 354),
        ("2rev14", 14, 74),
    ):
        result = subprocess.run(
            console_command(
                python, family, "--seed", "120+pi", "--nth", "2", "--format", "json"
            ),
            cwd=tmp_path,
            env=env,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        assert result.returncode == 0, result
        band = json.loads(result.stdout)["info"]["spatial.digit-band"]
        assert band["start"] < 0
        value = 0
        for digit in band["digits"][: 1 - band["start"]]:
            value = radix * value + digit
        assert value == expected
