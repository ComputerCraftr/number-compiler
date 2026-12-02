"""Fresh-wheel M13 decision through the installed command and module."""

from __future__ import annotations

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
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_m13_progression_installed_cli(
    mode: Literal["pure", "native"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    for entry in (console_command, module_command):
        result = subprocess.run(
            entry(
                interpreter,
                "mersenne",
                "--nth",
                "13",
                "--no-value",
                "--format",
                "json",
                "--info",
                "number-theory.primality",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=True,
        )
        packet = json.loads(result.stdout)["info"]["number-theory.primality"]
        assert packet["decided"] and packet["status"] == "prime"
        assert (
            packet["certificate"]["method"]
            == "terminal-threshold:mersenne-source-divisor-progression"
        )
        assert packet["certificate"]["carrier_enumeration"] == "not-performed"
        assert packet["factor_witness"] is None
