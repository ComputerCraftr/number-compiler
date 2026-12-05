"""Fresh-wheel tests for guarded physical staircase fronts."""

import json
import subprocess
from collections.abc import Callable
from itertools import cycle, islice
from pathlib import Path
from typing import Any, Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from devtools.verification.oracles.sequence_arithmetic import reverse_multiply_literal
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)
from tests.support.reflected_staircase import (
    literal_staircase_row,
    staircase_station_seed,
)


def _installed_band(
    mode: Literal["native", "pure"],
    launch: Callable[..., list[str]],
    tmp_path: Path,
    multiplier: int,
    seed: int,
    ticks: int,
    start: int,
    count: int,
    *extra: str,
    materialize: bool = False,
) -> tuple[dict[str, Any], dict[str, int]]:
    result = subprocess.run(
        launch(
            installed_interpreter(mode),
            f"{multiplier}rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            *(("--no-value",) if not materialize else ()),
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
            *extra,
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(result.stdout)
    value = str(reverse_multiply_literal(seed, ticks, multiplier))
    expected = value[::-1]
    assert packet["value"] == (value if materialize else None)
    assert (
        packet["info"]["spatial.digit-band"]["digits"]
        == expected[start : start + count]
    )
    construction = packet["info"]["metrics"]["execution_metrics"]["construction"]
    return construction, dict(construction.get("reflected_strip_work") or ())


def _assert_front_band_only(construction: dict[str, Any], work: dict[str, int]) -> None:
    assert work["front_admissions"] == work["front_band_hits"] == 1
    assert construction["source_image_publications"] == 0
    assert construction["primitive_applications"] == 0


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
    ring = "9876543210"
    seed = int(("512966670" + "3" * 40 + ring[3:] + ring * 59 + ring[:3] + "1")[::-1])
    start, count = 150, 14
    checkpoint_span = 64
    after_checkpoint = checkpoint_span + 2
    literal = str(reverse_multiply_literal(seed, after_checkpoint, 5))[::-1]
    assert literal[start : start + count] == "23171614922317"
    for launch, ticks in (
        (console_command, checkpoint_span // 2),
        (console_command, checkpoint_span),
        (module_command, after_checkpoint),
    ):
        construction, work = _installed_band(
            mode, launch, tmp_path, 5, seed, ticks, start, count
        )
        sheet_limit = ticks if ticks <= checkpoint_span else ticks - checkpoint_span
        assert work.get("staircase_local_sheets", 0) <= sheet_limit
        assert construction["source_image_publications"] == 0
        assert construction["primitive_applications"] == 0


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_five_staircase_next_uncovered_band(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    """Retain the former coverage boundary as an exact output regression."""
    ring = "9876543210"
    seed = int(("512966670" + "3" * 40 + ring[3:] + ring * 59 + ring[:3] + "1")[::-1])
    _installed_band(mode, module_command, tmp_path, 5, seed, 130, 150, 14)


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
    construction, work = _installed_band(
        mode,
        launch,
        tmp_path,
        multiplier,
        seed,
        ticks,
        start,
        count,
        "--max-state-bits",
        "10000",
    )
    assert work["front_admissions"] == work["front_band_hits"] == 1
    assert work["front_fixed_returns"] > 0
    assert work["front_local_cells"] < start
    assert construction["source_image_publications"] == 0
    assert construction["primitive_applications"] == 0


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("multiplier", (2, 5))
def test_installed_six_station_band(
    mode: Literal["native", "pure"], multiplier: int, tmp_path: Path
) -> None:
    if multiplier == 2:
        launch, ticks, start = console_command, 1314, 1591
    else:
        launch, ticks, start = module_command, 1318, 1485
    seed = staircase_station_seed(multiplier, 6)
    construction, work = _installed_band(
        mode,
        launch,
        tmp_path,
        multiplier,
        seed,
        ticks,
        start,
        10,
        "--max-state-bits",
        "15000",
    )
    assert work["front_admissions"] == work["front_band_hits"] == 1
    assert work["front_fixed_returns"] >= 6
    assert construction["source_image_publications"] == 0
    assert construction["primitive_applications"] == 0


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("multiplier", (2, 5))
def test_installed_repeated_front_band(
    mode: Literal["native", "pure"], multiplier: int, tmp_path: Path
) -> None:
    launch = console_command if multiplier == 2 else module_command
    seed = staircase_station_seed(multiplier, 8)
    _, origin = literal_staircase_row(seed, multiplier, 12)
    construction, work = _installed_band(
        mode,
        launch,
        tmp_path,
        multiplier,
        seed,
        24,
        630 - origin,
        10,
        "--max-state-bits",
        "15000",
    )
    _assert_front_band_only(construction, work)
    if multiplier == 2:
        assert work["front_fixed_train_issues"] == 1
    assert work["front_local_cells"] < 800


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("multiplier", (2, 5))
def test_installed_wide_front_band_crosses_ordered_stations(
    mode: Literal["native", "pure"], multiplier: int, tmp_path: Path
) -> None:
    launch = console_command if multiplier == 2 else module_command
    seed = staircase_station_seed(multiplier, 6)
    _, origin = literal_staircase_row(seed, multiplier, 12)
    start = 606 + 24 - origin + 4
    construction, work = _installed_band(
        mode,
        launch,
        tmp_path,
        multiplier,
        seed,
        24,
        start,
        800,
        "--max-state-bits",
        "15000",
    )
    _assert_front_band_only(construction, work)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("after_last_crossing", (False, True))
def test_installed_patterned_front_band_and_endpoint(
    mode: Literal["native", "pure"],
    multiplier: int,
    after_last_crossing: bool,
    tmp_path: Path,
) -> None:
    launch = console_command if multiplier == 2 else module_command
    stations, pitches = 18, (17, 129, 23)
    seed = staircase_station_seed(multiplier, stations, pitches=pitches)
    if after_last_crossing:
        distance = 32 + sum(islice(cycle(pitches), stations - 1))
        pairs = distance // 2 + 8
    else:
        pairs = 12
    _, origin = literal_staircase_row(seed, multiplier, pairs)
    start = 606 + 2 * pairs - origin
    request = (mode, launch, tmp_path, multiplier, seed, 2 * pairs, start, 32)
    construction, work = _installed_band(*request, "--max-state-bits", "15000")
    _assert_front_band_only(construction, work)
    assert work["front_local_cells"] < 1300
    _installed_band(*request, "--max-state-bits", "15000", materialize=True)
