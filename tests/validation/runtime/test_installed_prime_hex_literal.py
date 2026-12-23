"""Installed literal hexadecimal carry readout against physical arithmetic."""

from __future__ import annotations

import json
import platform
import subprocess
from itertools import islice
from pathlib import Path
from typing import Literal, cast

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
    packet = _read_hex(mode, index, tmp_path, "--prime-hex-carry-mode", "literal")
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
            "-B",
            "-I",
            str(
                Path(__file__).resolve().parents[2]
                / "support/subprocess_probes/installed_prime_extension.py"
            ),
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


def _read_hex(
    mode: Literal["native", "pure"], index: int, tmp_path: Path, *options: str
) -> dict[str, object]:
    result = subprocess.run(
        console_command(
            installed_interpreter(mode),
            "prime",
            "--start",
            "7",
            "--nth",
            str(index),
            "--no-value",
            "--info",
            "arithmetic.hex-carry",
            *options,
            "--format",
            "json",
        ),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    packet = json.loads(result.stdout)["info"]["arithmetic.hex-carry"]
    assert isinstance(packet, dict)
    return cast(dict[str, object], packet)


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("index", (127, 128, 256, 511, 512, 1024))
def test_installed_hex_crossover(
    mode: Literal["native", "pure"], index: int, tmp_path: Path
) -> None:
    packet = _read_hex(mode, index, tmp_path)
    prime, _, products = next(islice(literal_hex_rows(), index, None))
    assert (packet["multiplier"], packet["unswapped"], packet["swapped"]) == (
        prime,
        *products,
    )
    for modulus in (5, 25):
        assert packet[f"matrices_mod{modulus}"] == [
            list(literal_hex_matrix(word, modulus)) for word in products
        ]
    accelerated = (
        mode == "native"
        and platform.system() == "Linux"
        and platform.machine().lower() in {"x86_64", "amd64"}
        and index >= 128
    )
    assert packet["mode"] == ("paired-window" if accelerated else "literal")
    assert packet["rows_computed"] == (1 if accelerated else index + 1)
    assert packet.get("native_window_steps", 0) == (index if accelerated else 0)
    assert packet.get("native_factor_segments", 0) == (
        (index + 63) // 64 if accelerated else 0
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_hex_rank_work_and_stage_limits(
    mode: Literal["pure", "native"], tmp_path: Path
) -> None:
    args = ("--max-prime-work", "351579", "--max-prime-stages", "1028")
    exact = _read_hex(mode, 1024, tmp_path, *args)
    assert exact["multiplier"] == 8191
    for index, options, expected in (
        (1025, (), "below 1025"),
        (1024, ("--max-prime-work", "351578"), "work budget"),
        (1024, ("--max-prime-stages", "1027"), "stage budget"),
    ):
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
            *options,
            "--format",
            "json",
        )
        denied = subprocess.run(
            command,
            env=installed_environment(),
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=20,
            check=False,
        )
        assert denied.returncode == 2
        if index == 1025:
            assert expected in denied.stderr and not denied.stdout
        else:
            refusal = json.loads(denied.stdout)
            assert refusal["status"] == "budget_exhausted"
            assert expected in refusal["error"]["message"]
            assert "value" not in refusal and "info" not in refusal
