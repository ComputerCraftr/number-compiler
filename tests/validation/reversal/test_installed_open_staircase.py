"""Fresh-wheel tests for open staircase fronts crossing two stations."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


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
