"""Exercise the gain receiver through both installed CLI entry points."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.gain_reference import gain_reference
from tests.support.installed_wheel_fixture import (
    console_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_gain_coefficients(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    ticks = 1 << 4096
    for entry, order, coordinate in (
        (console_command, ticks - 9, "excess"),
        (module_command, ticks // 2, "total"),
    ):
        completed = subprocess.run(
            entry(
                interpreter,
                "antihydra",
                "--nth",
                str(ticks),
                "--no-value",
                "--info",
                "arithmetic.gain-hasse",
                "--arithmetic-gain-order",
                str(order),
                "--arithmetic-gain-bits",
                "96",
                "--arithmetic-gain-coordinate",
                coordinate,
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            check=True,
            timeout=15,
        )
        packet = json.loads(completed.stdout)
        result = packet["info"]["arithmetic.gain-hasse"]
        assert packet["value"] is None and result["index"] == ticks
        assert result["coordinate"] == coordinate
        if coordinate == "excess":
            assert result["value"] == gain_reference(ticks, order, 96, excess=True)
            assert result["prefix_steps"] == 9
        else:
            assert result["value"] % 256 == gain_reference(ticks, order, 8, middle=True)
            assert result["prefix_steps"] == 96 and result["block_reads"] > 0


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_normalized_source_cuts(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    expected_border = 5853
    for _ in range(11):
        expected_border = (
            (3 * expected_border + 1) // 2
            if expected_border % 2
            else expected_border // 2
        )
    for entry, selector, steps, expected in (
        (console_command, ("collatz", "--seed", "1"), (1 << 4096) + 1, 2),
        (module_command, ("collatz", "--seed", "5853"), 11, expected_border),
        (module_command, ("collatz", "--seed", "5853"), 14, None),
        (module_command, ("antihydra",), 3, 26),
        (module_command, ("antihydra",), 4, None),
    ):
        completed = subprocess.run(
            entry(
                interpreter,
                *selector,
                "--nth",
                "0",
                "--no-value",
                "--info",
                "arithmetic.normalized-residue",
                "--arithmetic-normalized-steps",
                str(steps),
                "--arithmetic-normalized-bits",
                "96",
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
        )
        packet = json.loads(completed.stdout)
        result = packet["info"]["arithmetic.normalized-residue"]
        assert packet["value"] is None and result["steps"] == steps
        if expected is None:
            assert completed.returncode == 3 and result["status"] == "unknown"
        else:
            assert completed.returncode == 0 and result["value"] == expected
