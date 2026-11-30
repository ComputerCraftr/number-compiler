"""A fresh wheel resolves F6 through its source-bound theorem demand."""

import json
import os
import subprocess

import pytest

from tests.support.installed_wheel_fixture import console_command, installed_environment


@pytest.mark.validation
@pytest.mark.parametrize(
    "variable",
    ("NUMBER_COMPILER_INSTALLED_PYTHON", "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"),
)
def test_installed_fermat_six_primality(variable: str) -> None:
    python = os.environ.get(variable)
    if python is None:
        pytest.skip("requires a fresh installed wheel")
    result = subprocess.run(
        console_command(
            python,
            "fermat",
            "--nth",
            "6",
            "--no-value",
            "--info",
            "number-theory.primality",
            "--format",
            "json",
        ),
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=30,
    )
    packet = json.loads(result.stdout)["info"]["number-theory.primality"]
    assert packet["status"] == "composite"
    assert packet["method"] == "fermat-preissued-annihilator-contradiction"
    assert packet["factor_witness"] is None
