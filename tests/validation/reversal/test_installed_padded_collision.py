"""Installed CLI/API and independent cycle controls for the padded contacts."""

import json
import os
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("family", ("double", "five"))
def test_installed_padded_contacts(
    mode: Literal["native", "pure"], family: Literal["double", "five"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    fixture = Path(__file__).with_name("padded_collision_installed_fixture.py")
    evidence = subprocess.run(
        fixture_command(interpreter, fixture, mode, family),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=20,
        check=True,
    )
    report = json.loads(evidence.stdout)
    assert report["ticks"] == 1_000_284
    if family == "five":
        assert report["digits"] == "33333846153333333297033333"
        return
    assert report["digits"] == "514851485148330792"

    inlet = "2433" + "3" * 120 + "079251666648" + "3" * 104 + "3371"
    seed = inlet[::-1]
    literal = int(seed)
    for _ in range(24):
        literal = 2 * int(str(literal)[::-1])
    coord = 126
    result = subprocess.run(
        console_command(
            interpreter,
            "2rev10",
            "--seed",
            seed,
            "--nth",
            "24",
            "--no-value",
            "--format",
            "json",
            "--info",
            "spatial.stencil",
            "--spatial-stencil-position",
            str(coord),
            "--info",
            "metrics",
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(result.stdout)["info"]
    assert packet["spatial.stencil"]["digit"] == int(str(literal)[-1 - coord])
    construction = packet["metrics"]["execution_metrics"]["construction"]
    work = dict(construction["reflected_strip_work"])
    assert work["contact_admissions"] == work["contact_digit_hits"] == 1
    assert "native_reverse_work" not in construction


@pytest.mark.validation
def test_staircase_cycle_has_the_checked_first_return(tmp_path: Path) -> None:
    source = Path(__file__).with_name("staircase_cycle_oracle.cpp")
    binary = tmp_path / "staircase-cycle"
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            str(source),
            "-o",
            str(binary),
        ],
        cwd=tmp_path,
        check=True,
        timeout=15,
    )
    result = subprocess.run(
        [str(binary)],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        check=True,
        timeout=15,
    )
    assert result.stdout.strip() == "39591935"
