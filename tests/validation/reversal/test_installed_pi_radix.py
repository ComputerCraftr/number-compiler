"""Installed CLI windows retain source valuation for exact pi offsets."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.api.test_xor_real import pi_radix_reference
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
        multiplier = int(family[0])
        for offset in (120, 997):
            result = subprocess.run(
                console_command(
                    python,
                    family,
                    "--seed",
                    f"{offset}+pi",
                    "--nth",
                    "2",
                    "--format",
                    "json",
                ),
                cwd=tmp_path,
                env=env,
                capture_output=True,
                text=True,
                timeout=30,
                check=True,
            )
            packet = json.loads(result.stdout)
            assert packet["family"] == family and packet["output_base"] == radix
            band = packet["info"]["spatial.digit-band"]
            start, digits = band["start"], band["digits"]
            assert band["coordinate"] == "radix_relative_left_to_right"
            assert start < 0 and start + len(digits) == 17
            assert digits == pi_radix_reference(
                radix, multiplier, start, len(digits), offset
            )
            value = 0
            for digit in digits[: 1 - start]:
                value = radix * value + digit
            if offset == 120:
                assert value == expected
