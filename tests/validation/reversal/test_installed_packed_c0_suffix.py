"""Validate both wheel distributions through the maintained 2rev10 command."""

from __future__ import annotations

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
)
from tests.validation.reversal.packed_c0_suffix_fixture import arguments


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_packed_suffix_returns_without_reopening_source(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    installed = installed_interpreter(mode)
    environment = installed_environment()
    environment.pop("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", None)
    result = subprocess.run(
        console_command(installed, *arguments(9967)),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    point = json.loads(result.stdout)["info"]["spatial.stencil"]
    assert (point["digit"], point["width"], point["prefix_steps"]) == (6, 4983, 1789)
    result = subprocess.run(
        fixture_command(
            installed, Path(__file__).with_name("packed_c0_suffix_fixture.py")
        ),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    evidence = json.loads(result.stdout)
    assert evidence["charged_cells"] + evidence["miter_cells"] < 8 * 1024 * 1024
    assert evidence["peak_ledger_entries"] < 20000
