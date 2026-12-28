"""Check installed native and pure rational XOR console paths."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


def _run_fixture(mode: Literal["native", "pure"], cwd: Path, *args: str) -> str:
    fixture = Path(__file__).with_name("installed_xor_rational_query_fixture.py")
    result = subprocess.run(
        fixture_command(installed_interpreter(mode), fixture, *args, "--mode", mode),
        cwd=cwd,
        env=installed_environment(),
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    return result.stdout


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_xor_rational_query_console(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    packet = json.loads(_run_fixture(mode, tmp_path))
    assert packet["mode"] == mode and packet["boundary"] > 0
    expected = {
        "xor2rev8": {"1/2", "9/8", "1/3", "1/7", "5/19", "8/7", "862/7"},
        "xor3rev8": {"1/8", "1/7", "2/5", "4/7", "8/7", "862/7"},
    }
    cases = [(case["family"], case["seed"]) for case in packet["cases"]]
    assert len(cases) == len(set(cases))
    assert set(cases) == {
        (family, seed) for family, seeds in expected.items() for seed in seeds
    }
    divisions = {
        "1/2x2": [25, 1],
        "9/8x2": [25, 1],
        "1/8x3": [25, 1],
        "1/7x2": [25, 25],
    }
    assert packet["source_divmods"] == (divisions if mode == "native" else {})
    assert packet["cycle"]["funded"]["next"] == 6
    assert packet["cycle"]["funded"]["native"] == (6 if mode == "native" else 0)
    assert packet["cycle"]["funded"]["checks"] >= 6
    assert packet["cycle"]["refused"]["next"] == 2
    assert packet["cycle"]["refused"]["native"] == 0
    assert packet["cycle"]["error"] == "fixed-marker source exceeds work budget"
    for case in packet["cases"]:
        assert case["counts"] == {"native": int(mode == "native"), "checks": 3}
        assert case["off_ns"] > 0 and case["on_ns"] > 0


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_xor_pi_query_console(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    packet = json.loads(_run_fixture(mode, tmp_path, "--kind", "pi"))
    assert packet["mode"] == mode and len(packet["cases"]) == 2
    for case in packet["cases"]:
        assert case["counts"]["native"] == int(mode == "native")
        assert case["counts"]["checks"] == 3
        assert case["cold_off_ns"] > 0 and case["cold_on_ns"] > 0
        assert all(value > 0 for value in case["warm_ns"].values())


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_xor_affine_query(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    packet = json.loads(_run_fixture(mode, tmp_path, "--kind", "affine"))
    assert packet["mode"] == mode and len(packet["cases"]) == 12


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_xor_e_query(mode: Literal["native", "pure"], tmp_path: Path) -> None:
    packet = json.loads(_run_fixture(mode, tmp_path, "--kind", "e"))
    assert packet["mode"] == mode and len(packet["cases"]) == 12
