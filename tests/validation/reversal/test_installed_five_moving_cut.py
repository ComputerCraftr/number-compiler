"""Exercise the moving-cut observation on fresh installed wheels."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_moving_cut(mode: Literal["native", "pure"], tmp_path: Path) -> None:
    python = installed_interpreter(mode)
    subprocess.run(
        fixture_command(
            python,
            Path(__file__).with_name("five_moving_cut_installed_fixture.py"),
            mode,
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    value = 196
    for _ in range(2101):
        value = 5 * int(str(value)[::-1])
    for entry in (console_command, module_command):
        run = subprocess.run(
            entry(
                python,
                "5rev10",
                "--seed",
                "196",
                "--nth",
                "2101",
                "--no-value",
                "--info",
                "temporal.closed-form",
                "--temporal-closed-form-digits",
                "4",
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        packet = json.loads(run.stdout)["info"]["temporal.closed-form"]
        if packet["status"] == "available":
            assert run.returncode == 0
            assert (
                packet["views"]["endpoint"]["value"]["physical_low_residue"]
                == value % 10000
            )
        else:
            assert run.returncode == 3
            assert mode == "pure"
            assert packet["status"] == "unavailable"
            assert "budget" in packet["views"]["endpoint"]["value"]["reason"]
