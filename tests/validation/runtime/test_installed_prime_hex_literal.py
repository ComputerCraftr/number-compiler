"""Installed literal hexadecimal carry readout against physical arithmetic."""

from __future__ import annotations

import json
import subprocess
from itertools import islice
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.prime.support.hexadecimal_oracle import (
    literal_hex_matrix,
    literal_hex_rows,
)
from tests.support.installed_wheel_fixture import console_command, installed_interpreter

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("index", (14, 49, 128))
def test_installed_literal_hex_carry_matches_physical_source(
    mode: Literal["native", "pure"], index: int, tmp_path: Path
) -> None:
    prime, _, expected = next(islice(literal_hex_rows(), index, None))
    command = console_command(
        installed_interpreter(mode),
        "prime",
        "--start",
        "7",
        "--nth",
        str(index),
        "--no-value",
        "--info",
        "arithmetic.hex-carry",
        "--prime-hex-carry-mode",
        "literal",
        "--format",
        "json",
    )
    result = subprocess.run(
        command,
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    packet = json.loads(result.stdout)["info"]["arithmetic.hex-carry"]
    assert (packet["multiplier"], packet["unswapped"], packet["swapped"]) == (
        prime,
        *expected,
    )
    assert packet["matrices_mod25"] == [
        list(literal_hex_matrix(digits, 25)) for digits in expected
    ]
    assert packet["mode"] == "literal"


def test_installed_native_prime_exports_initializer(tmp_path: Path) -> None:
    """The mixed-language bridge preserves the extension's CPython ABI."""
    interpreter = installed_interpreter("native")
    resolved = subprocess.run(
        [
            interpreter,
            "-I",
            "-c",
            "import number_compiler.kernels._prime_count as m; print(m.__file__)",
        ],
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    symbols = subprocess.run(
        ["nm", "-g", resolved.stdout.strip()],
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    assert any(
        line.split()
        and line.split()[-1] in {"PyInit__prime_count", "_PyInit__prime_count"}
        for line in symbols.stdout.splitlines()
    )
