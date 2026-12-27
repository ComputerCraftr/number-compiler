"""Installed binary CLI and source-issued powered publication agree."""

import json
from fractions import Fraction
from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import (
    installed_interpreter,
    run_installed_console,
    run_installed_wheel_fixture,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_binary_core(
    mode: Literal["native", "pure"], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    value = 16
    for _ in range(1000):
        value += int(bin(value)[2:][::-1], 2)
    flag_name = "NUMBER_COMPILER_EXPERIMENTAL_BINARY_SHEATH"
    for flag in (None, "0", "1"):
        if flag is None:
            monkeypatch.delenv(flag_name, raising=False)
        else:
            monkeypatch.setenv(flag_name, flag)
        result = run_installed_console(
            installed_interpreter(mode),
            tmp_path,
            "reverse-add",
            "--seed",
            "16",
            "--base",
            "2",
            "--nth",
            "1000",
            "--output-base",
            "2",
        )
        assert result.stdout.strip() == bin(value)[2:]
    fixture = Path(__file__).with_name("installed_binary_core_fixture.py")
    run_installed_wheel_fixture(fixture, mode)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_binary_rational_return(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    denominator = (1 << 20) - 1
    numerator = 56 * (denominator // 55)
    for _ in range(256):
        whole, residue = divmod(numerator, denominator)
        assert residue
        numerator += int(f"{residue:020b}"[::-1], 2) << whole.bit_length()
    result = run_installed_console(
        installed_interpreter(mode),
        tmp_path,
        "reverse-add",
        "--seed",
        "56/55",
        "--base",
        "2",
        "--nth",
        "256",
        "--format",
        "json",
    )
    assert json.loads(result.stdout)["value"] == str(Fraction(numerator, denominator))
