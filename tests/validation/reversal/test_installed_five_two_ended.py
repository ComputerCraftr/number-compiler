"""Exercise five-reversal edge checkpoints through a fresh installed wheel."""

import os
import subprocess
from pathlib import Path

import pytest

from tests.support.installed_wheel_fixture import installed_environment


@pytest.mark.validation
def test_installed_five_two_ended_transfer() -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires a fresh native installed wheel")
    subprocess.run(
        [python, "-I", str(Path(__file__).with_name("five_two_ended_fixture.py"))],
        check=True,
        timeout=30,
        env=installed_environment(),
    )


@pytest.mark.validation
def test_pure_wheel_uses_exact_fallback_for_wide_source() -> None:
    native = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    pure = os.environ.get("NUMBER_COMPILER_INSTALLED_PURE_PYTHON")
    if native is None or pure is None:
        pytest.skip("requires fresh native and pure installed wheels")
    args = [
        "5rev10",
        "--seed",
        "31415926" * 90,
        "--nth",
        "33",
        "--max-steps",
        "128",
        "--max-state-bits",
        "4096",
        "--no-value",
        "--info",
        "temporal.matrix",
        "--temporal-matrix-kind",
        "source-transfer",
        "--temporal-matrix-steps",
        "17",
        "--format",
        "json",
    ]
    env = dict(installed_environment(), NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS="1")
    packets: list[str] = []
    for python in (native, pure):
        result = subprocess.run(
            [str(Path(python).with_name("number-compiler")), *args],
            env=env,
            capture_output=True,
            text=True,
            check=True,
            timeout=30,
        )
        packets.append(result.stdout)
    assert packets[0] == packets[1]
