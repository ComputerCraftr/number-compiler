"""Exercise five-reversal edge checkpoints through a fresh installed wheel."""

import subprocess
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
)


@pytest.mark.validation
def test_installed_five_two_ended_transfer(tmp_path: Path) -> None:
    python = installed_interpreter("native")
    subprocess.run(
        fixture_command(python, Path(__file__).with_name("five_two_ended_fixture.py")),
        cwd=tmp_path,
        check=True,
        timeout=30,
        env=installed_environment(),
    )


@pytest.mark.validation
def test_pure_wheel_uses_exact_fallback_for_wide_source(tmp_path: Path) -> None:
    native = installed_interpreter("native")
    pure = installed_interpreter("pure")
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
            console_command(python, *args),
            cwd=tmp_path,
            env=env,
            capture_output=True,
            text=True,
            check=True,
            timeout=30,
        )
        packets.append(result.stdout)
    assert packets[0] == packets[1]
