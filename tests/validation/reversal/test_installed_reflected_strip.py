"""Installed wheel controls for source-owned reflected digit and band lookup."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    fixture_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_reflected_source_bands(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    fixture = Path(__file__).with_name("reflected_strip_installed_fixture.py")
    result = subprocess.run(
        fixture_command(python, fixture, mode),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=20,
        check=True,
    )
    values = json.loads(result.stdout)
    assert len(values["2"]) == 32 and len(set(values["2"])) > 1
    assert values["5"] == "6" * 32

    tiles = ("029703297", "029702967")
    seed = "17" + "".join(tiles[index.bit_count() % 2] for index in range(160)) + "42"
    result = subprocess.run(
        module_command(
            python,
            "2rev10",
            "--seed",
            seed,
            "--nth",
            "512",
            "--max-state-bits",
            "20000",
            "--no-value",
            "--format",
            "json",
            "--info",
            "spatial.stencil",
            "--spatial-stencil-position",
            "800",
            "--info",
            "metrics",
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=20,
        check=True,
    )
    packet = json.loads(result.stdout)["info"]
    assert packet["spatial.stencil"]["digit"] == int(values["2"][0])
    construction = packet["metrics"]["execution_metrics"]["construction"]
    work = dict(construction["reflected_strip_work"])
    assert work["guard_admissions"] == work["digit_hits"] == 1
    assert "native_reverse_work" not in construction


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_source_first_full_reflected_endpoint(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    fixture = Path(__file__).with_name("reflected_strip_installed_fixture.py")
    subprocess.run(
        fixture_command(python, fixture, mode, "whole"),
        cwd=tmp_path,
        env={
            **installed_environment(),
            "NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY": "1",
        },
        capture_output=True,
        text=True,
        timeout=20,
        check=True,
    )
    seed = "70" + "6" * 794 + "1400"
    expected = int(seed)
    for _ in range(32):
        expected = 5 * int(str(expected)[::-1])
    result = subprocess.run(
        module_command(
            python,
            "5rev10",
            "--seed",
            seed,
            "--nth",
            "32",
            "--info",
            "metrics",
            "--format",
            "json",
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=20,
        check=True,
    )
    response = json.loads(result.stdout)
    assert response["value"] == str(expected)
    construction = response["info"]["metrics"]["execution_metrics"]["construction"]
    work = dict(construction["five_reverse_work"])
    assert work["uniform_band_actions"] == 1
    assert work["uniform_band_symbols"] == 762
