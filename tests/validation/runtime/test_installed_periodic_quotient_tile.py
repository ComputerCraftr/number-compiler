"""Differential checks for the optional binary predecessor word-RAM leaf."""

from __future__ import annotations

import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.power_numbers.support.predecessor import literal_predecessor
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_periodic_wordram_abi(
    mode: Literal["pure", "native"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT"] = "1"
    word = literal_predecessor(5, 4, 5)
    completed = subprocess.run(
        fixture_command(
            interpreter,
            Path(__file__).with_name("predecessor_wordram_fixture.py"),
            mode,
            str(word % 65537),
            str(word % 65535),
        ),
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        timeout=15,
    )
    if mode == "native" and completed.returncode == 5:
        pytest.skip("wheel was built without the optional periodic quotient tile")
    assert completed.returncode == 0, completed.stderr
