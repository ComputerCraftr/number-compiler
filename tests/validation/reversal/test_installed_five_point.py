"""Fresh-wheel dispatch, fallback and refusal at the five-reversal receiver."""

import json
import os
import subprocess
from pathlib import Path

import pytest

from tests.support.installed_wheel_fixture import installed_environment


@pytest.mark.validation
@pytest.mark.parametrize(
    ("source", "position", "bits", "digit", "action", "guards"),
    [
        (123456789110, 4, 4096, 9, 1, 1),
        (123456789310, 4, 4096, 7, 1, 1),
        (123456789140, 4, 4096, 7, 1, 1),
        (123456789340, 4, 4096, 9, 1, 1),
        (173485, 4, 4096, 0, 1, 1),
        (123456789110, 0, 4096, 0, 1, 1),
        (2000010, 7, 4096, 0, 1, 1),
        (1500010, 7, 4096, 3, 1, 1),
        (2200010, 6, 4096, 2, 1, 1),
        (2210010, 6, 4096, 0, 1, 1),
        (123456789110, 20, 4096, 0, 0, 0),
        (123456789100, 4, 4096, 7, 0, 1),
        (123456789110, 4, 42, 9, 0, 0),
        (123456789110, 4, 37, None, 0, 0),
    ],
)
def test_installed_five_point(
    source: int, position: int, bits: int, digit: int | None, action: int, guards: int
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires a fresh installed wheel")
    runner = Path(__file__).with_name("five_point_installed_fixture.py")
    run = subprocess.run(
        [
            python,
            "-I",
            str(runner),
            str(source),
            str(position),
            str(bits),
            str(action * 4),
        ],
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
        env=installed_environment(),
    )
    packet = json.loads(run.stdout)
    counts = packet.pop("work")
    assert counts["actions"] == action
    assert counts["guard_reads"] == guards
    assert counts["source_reads"] == 5 * action
    assert counts["endpoints"] == 1 - action
    if action:
        assert counts["cones"] == counts["steps"] == 0
    elif digit is not None:
        assert counts["cones"] > 0 and counts["steps"] == 4
    if digit is None:
        assert "next state" in packet["error"]
        assert counts["steps"] > 0
    else:
        assert packet == {"digit": digit}
