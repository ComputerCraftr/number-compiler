"""Check the wheel's distinct ordered, polynomial and support outputs."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_cf_coefficients(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    cases: list[tuple[list[str], str, object]] = [
        (
            ["--continued-fraction-complete-rows", "256", "--modulus", "5"],
            "matrix",
            [3, 4, 1, 0],
        ),
        (["--continued-fraction-exact-count", "9,9,5,0,1,31,32,3"], "count", 27),
        (["--continued-fraction-defect", "9,9,5,0,1,31,32,3"], "parity", 1),
        (
            [
                "--continued-fraction-temporal-band",
                "2,2,2,100000001",
                "--continued-fraction-covector=-1,-6,2",
                "--modulus",
                "625",
                "--max-observer-terms",
                "0",
            ],
            "coefficients",
            [624, 619, 2],
        ),
        (
            [
                "--continued-fraction-polynomial=-1,0,0,225",
                "--continued-fraction-max-coefficients",
                "2",
            ],
            "decision",
            "excluded",
        ),
        (
            [
                "--continued-fraction-complete-rows",
                "2",
                "--modulus",
                "5",
                "--continued-fraction-covector=0,-1,0,0,0,1,0",
            ],
            "coefficients",
            [0, 1, 0, 0, 0, 4, 0],
        ),
    ]
    for i, (args, key, expected) in enumerate(cases):
        entry = console_command if i % 2 else module_command
        call = subprocess.run(
            entry(
                python,
                "antihydra",
                "--nth",
                "0",
                "--no-value",
                "--info",
                "arithmetic.continued-fraction",
                "--format",
                "json",
                *args,
            ),
            cwd=tmp_path,
            env=installed_environment(),
            text=True,
            capture_output=True,
            check=True,
            timeout=15,
        )
        packet = json.loads(call.stdout)["info"]["arithmetic.continued-fraction"]
        assert packet[key] == expected
        if key == "parity":
            assert "count" not in packet
