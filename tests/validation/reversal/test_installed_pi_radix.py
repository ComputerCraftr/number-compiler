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


def assert_integer_part(
    digits: list[int], start: int, radix: int, expected: int
) -> None:
    """Check the units-aligned whole value, including every significant digit."""
    assert start <= 0 < start + len(digits)
    value = 0
    for digit in digits[: 1 - start]:
        value = radix * value + digit
    assert value == expected


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_pi_radix_windows(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    env = installed_environment()
    env["NUMBER_COMPILER_EXPERIMENTAL_OPEN_H"] = "1"
    for family, radix, expected_120, expected_997 in (
        ("2rev10", 10, 492, 4000),
        ("5rev10", 10, 2533, 25002),
        ("2rev6", 6, 60, 978),
        ("3rev6", 6, 354, 565),
        ("2rev14", 14, 74, 4000),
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
            expected = expected_120 if offset == 120 else expected_997
            assert_integer_part(digits, start, radix, expected)
            if offset == 120:
                explicit = subprocess.run(
                    console_command(
                        python,
                        family,
                        "--seed",
                        f"{offset}+pi",
                        "--nth",
                        "2",
                        "--format",
                        "json",
                        "--spatial-band-start",
                        "0",
                        "--spatial-band-count",
                        "8",
                    ),
                    cwd=tmp_path,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=True,
                )
                selected = json.loads(explicit.stdout)["info"]["spatial.digit-band"]
                assert selected["start"] == 0
                assert selected["coordinate"] == "radix_relative_left_to_right"
                assert selected["digits"] == pi_radix_reference(
                    radix, multiplier, 0, 8, offset
                )
            if family in ("2rev6", "3rev6") and offset == 120:
                args = [
                    family,
                    "--seed",
                    "120+pi",
                    "--nth",
                    "2",
                    "--format",
                    "json",
                    "--spatial-band-start",
                    "0",
                    "--spatial-band-count",
                    "3",
                    "--max-output-bits",
                ]
                for cap in (8, 9):
                    bounded = subprocess.run(
                        console_command(python, *args, str(cap)),
                        cwd=tmp_path,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=30,
                        check=False,
                    )
                    packet = json.loads(bounded.stdout)
                    if cap == 8:
                        assert bounded.returncode == 2
                        assert packet["status"] == "budget_exhausted"
                    else:
                        assert bounded.returncode == 0
                        assert packet["info"]["spatial.digit-band"][
                            "digits"
                        ] == pi_radix_reference(radix, multiplier, 0, 3, offset)
            if family == "5rev10" and offset == 997:
                assert "".join(map(str, digits[1 - start :])) == "5378709381499458"
                first = next(index for index, digit in enumerate(digits) if digit)
                truncated = digits[first + 1 :]
                shifted_start = start + first + 1
                assert_integer_part(truncated, shifted_start, radix, 5002)
                with pytest.raises(AssertionError):
                    assert_integer_part(truncated, shifted_start, radix, expected)
