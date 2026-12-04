"""Check the installed Mersenne matrix above the materialization limit."""

import json
import subprocess
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_mersenne_matrix_uses_its_residue_only(
    mode: Literal["native", "pure"],
) -> None:
    exponent, position, steps = 1_000_001, 2, 3
    result = subprocess.run(
        console_command(
            installed_interpreter(mode),
            "mersenne",
            "--nth",
            str(exponent),
            "--no-value",
            "--info",
            "temporal.matrix",
            "--temporal-matrix-steps",
            str(steps),
            "--temporal-matrix-digit-position",
            str(position),
            "--format",
            "json",
        ),
        env=installed_environment(),
        check=True,
        capture_output=True,
        text=True,
        timeout=10,
    )
    packet = json.loads(result.stdout)["info"]["temporal.matrix"]
    lower = int(10**position)
    modulus = 10 * lower
    root = (2 * (pow(2, exponent, modulus) - 1)) % modulus
    expected = [digit * lower + root % lower for digit in range(10)]
    for _ in range(steps):
        expected = [(value * value - 2) % modulus for value in expected]
    assert packet["candidate_exponent"] == exponent
    assert packet["source_residue"] == root
    assert packet["conditional_endpoint_residues"] == expected
    assert packet["selected_endpoint_residue"] == expected[root // lower]
    assert packet["source_integer_materialized"] is False
    assert packet["primality_authority"] is False
