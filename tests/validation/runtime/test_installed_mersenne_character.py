"""The M11 proof and supplied carry band work from each installed wheel."""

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
    run_installed_wheel_fixture,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_mersenne_character_and_carry(
    mode: Literal["pure", "native"],
) -> None:
    python = installed_interpreter(mode)
    options = (
        "mersenne",
        "--nth",
        "11",
        "--no-value",
        "--info",
        "number-theory.primality",
        "--format",
        "json",
    )
    for command in (console_command, module_command):
        output = subprocess.run(
            command(python, *options),
            env=installed_environment(),
            capture_output=True,
            text=True,
            check=True,
            timeout=30,
        )
        packet = json.loads(output.stdout)["info"]["number-theory.primality"]
        assert packet["status"] == "composite"
        assert packet["method"] == "mersenne-norm-one-character"
        assert packet["factor_witness"] is None
        evidence = packet["certificate"]
        assert evidence["character_replay"]["quadratic_products"] == 53
        assert "specialization_raw_squarings" not in evidence

    fixture = Path(__file__).with_name("mersenne_character_installed_fixture.py")
    run_installed_wheel_fixture(fixture, mode)
