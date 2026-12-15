"""Check installed raw 15-power suffixes against independent integer arithmetic."""

import json
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.exact_integer_power import exact_integer_power
from tests.support.installed_wheel_fixture import (
    console_command,
    installed_interpreter,
    module_command,
)
from tests.support.semantic_oracles import literal_digit_matrix


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("entry", (console_command, module_command))
def test_installed_raw_suffix(
    mode: Literal["native", "pure"], entry: Callable[..., list[str]], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    for exponent, width, split, selector in (
        (7, 7, 3, ("--nth", "7")),
        (11, 7, 1, ("--nth", "11")),
        (128, 128, 127, ("--nth", "128")),
        (10**100, 7, 3, ("--nth-power10", "100")),
    ):
        command = entry(
            python,
            "antihydra",
            *selector,
            "--no-value",
            "--info",
            "arithmetic.raw-suffix",
            "--suffix-width",
            str(width),
            "--suffix-split",
            str(split),
            "--format",
            "json",
        )
        completed = subprocess.run(
            command,
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            check=True,
            timeout=15,
        )
        packet = json.loads(completed.stdout)["info"]["arithmetic.raw-suffix"]
        modulus = 10**width
        value = exact_integer_power(15, exponent, modulus)
        digits = str(value).zfill(width)
        following = str((15 * value) % modulus).zfill(width)
        assert packet["digits"] == digits
        assert packet["next_digits"] == following
        assert packet["matrix_mod5"] == list(literal_digit_matrix(digits, 5).entries)
        assert packet["matrix_mod25"] == list(literal_digit_matrix(digits, 25).entries)
        assert packet["next_matrix_mod5"] == list(
            literal_digit_matrix(following, 5).entries
        )
        assert packet["next_matrix_mod25"] == list(
            literal_digit_matrix(following, 25).entries
        )
        assert packet["split_carry"] == 15 * (value % 10**split) // 10**split
        assert packet["outgoing_carry"] == 15 * value // modulus
        assert 0 < packet["work_units"] <= 1_000_000
        refused = subprocess.run(
            [*command, "--max-observer-terms", str(packet["work_units"] - 1)],
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
        )
        assert refused.returncode == 2
        assert not refused.stdout


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_raw_suffix_invalid_guards(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    for exponent, width, split in (
        (6, 7, 3),
        (7, 6, 3),
        (129, 129, 3),
        (7, 7, 0),
        (7, 7, 7),
    ):
        result = subprocess.run(
            console_command(
                python,
                "antihydra",
                "--nth",
                str(exponent),
                "--no-value",
                "--info",
                "arithmetic.raw-suffix",
                "--suffix-width",
                str(width),
                "--suffix-split",
                str(split),
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
        )
        assert result.returncode == 2
        assert not result.stdout
