"""Installed literal hexadecimal carry readout against physical arithmetic."""

from __future__ import annotations

import json
import subprocess
from collections import Counter
from math import isqrt
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.prime.support.hexadecimal_oracle import literal_hex_matrix
from tests.support.installed_wheel_fixture import console_command, installed_interpreter

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("index", (14, 49, 128))
def test_installed_literal_hex_carry_matches_physical_source(
    mode: Literal["native", "pure"], index: int, tmp_path: Path
) -> None:
    primes = [p for p in range(7, 4096) if all(p % d for d in range(2, isqrt(p) + 1))]
    value = 2
    for prime in primes[: index + 1]:
        counts = Counter(format(value, "x"))
        word = "".join(digit * counts[digit] for digit in "123456789abcdef")
        swapped = word.translate(str.maketrans("1b", "b1"))
        expected = tuple(format(prime * int(item, 16), "x") for item in (word, swapped))
        value = int(expected[1], 16)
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
