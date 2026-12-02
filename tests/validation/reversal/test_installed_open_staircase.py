"""Fresh-wheel tests for guarded physical staircase fronts."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from devtools.verification.oracles.sequence_arithmetic import reverse_multiply_literal
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("multiplier", (2, 5))
def test_installed_staircase_crosses_two_physical_stations(
    mode: Literal["native", "pure"], multiplier: int, tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("padded_collision_installed_fixture.py")
    result = subprocess.run(
        fixture_command(
            installed_interpreter(mode),
            fixture,
            mode,
            "front-two" if multiplier == 2 else "front-five",
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=25,
        check=True,
    )
    report = json.loads(result.stdout)
    assert report["ticks"] == 1_000_286
    assert report["digits"] == ("116666483333" if multiplier == 2 else "226153333333")


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_five_staircase_digit_band(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    ring = "9876543210"
    seed = int(("512966670" + "3" * 40 + ring[3:] + ring * 59 + ring[:3] + "1")[::-1])
    start, count = 150, 14
    band_args = (
        "5rev10",
        "--seed",
        str(seed),
        "--no-value",
        "--info",
        "spatial.digit-band",
        "--info",
        "metrics",
        "--spatial-band-start",
        str(start),
        "--spatial-band-count",
        str(count),
        "--format",
        "json",
    )
    for launch, ticks in ((console_command, 32), (module_command, 66)):
        result = subprocess.run(
            launch(python, *band_args, "--nth", str(ticks)),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        packet = json.loads(result.stdout)
        expected = str(reverse_multiply_literal(seed, ticks, 5))[::-1]
        assert packet["value"] is None
        assert (
            packet["info"]["spatial.digit-band"]["digits"]
            == expected[start : start + count]
        )
        construction = packet["info"]["metrics"]["execution_metrics"]["construction"]
        work = dict(construction["reflected_strip_work"])
        if ticks == 32:
            assert work["staircase_band_hits"] == 1
            assert work["staircase_local_sheets"] <= 64
            assert construction["source_image_publications"] == 0
            assert construction["primitive_applications"] == 0
        else:
            assert "staircase_band_hits" not in work


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("multiplier", (2, 5))
def test_installed_four_station_band(
    mode: Literal["native", "pure"], multiplier: int, tmp_path: Path
) -> None:
    if multiplier == 2:
        chart = (
            "2433"
            + "3" * 346
            + "9876543210"
            + "3" * 22
            + ("51666648" + "3" * 250) * 3
            + "51666648"
            + "3" * 80
            + "3371"
        )
        launch, ticks, start = console_command, 798, 948
    else:
        chart = (
            "512966670"
            + "3" * 341
            + "9876543210"
            + "3" * 22
            + ("84615" + "3" * 254) * 3
            + "84615"
            + "3" * 80
            + "1"
        )
        launch, ticks, start = module_command, 800, 883
    seed = int(chart[::-1])
    count = 10
    result = subprocess.run(
        launch(
            installed_interpreter(mode),
            f"{multiplier}rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--max-state-bits",
            "10000",
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-start",
            str(start),
            "--spatial-band-count",
            str(count),
            "--format",
            "json",
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(result.stdout)
    expected = str(reverse_multiply_literal(seed, ticks, multiplier))[::-1]
    assert packet["value"] is None
    assert (
        packet["info"]["spatial.digit-band"]["digits"]
        == expected[start : start + count]
    )
    construction = packet["info"]["metrics"]["execution_metrics"]["construction"]
    work = dict(construction["reflected_strip_work"])
    assert work["front_admissions"] == work["front_band_hits"] == 1
    assert work["front_fixed_returns"] > 0
    assert work["front_local_cells"] < start
    assert construction["source_image_publications"] == 0
    assert construction["primitive_applications"] == 0
