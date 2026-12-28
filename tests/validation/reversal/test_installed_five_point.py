"""Fresh-wheel dispatch, fallback and refusal at the five-reversal receiver."""

import json
import os
import subprocess
from pathlib import Path
from typing import Literal, cast

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping
from tests.support.installed_wheel_fixture import (
    console_command,
    installed_interpreter,
)


def _point_packet(
    python: str, source: int, position: int, bits: int, repeats: int, *extra: str
) -> dict[str, object]:
    runner = Path(__file__).with_name("five_point_installed_fixture.py")
    run = subprocess.run(
        [
            python,
            "-B",
            "-I",
            str(runner),
            str(source),
            str(position),
            str(bits),
            str(repeats),
            *extra,
        ],
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
        env=installed_environment(),
    )
    packet = string_keyed_mapping(json.loads(run.stdout))
    assert packet is not None
    return dict(packet)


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
    packet = _point_packet(python, source, position, bits, action * 4)
    counts = cast(dict[str, int], packet.pop("work"))
    assert counts["actions"] == action
    assert counts["guard_reads"] == guards
    assert counts["source_reads"] == 5 * action
    assert counts["endpoints"] == 1 - action
    if action:
        assert counts["cones"] == counts["steps"] == 0
    elif digit is not None:
        assert counts["cones"] > 0 and counts["steps"] == 4
    if digit is None:
        error = packet["error"]
        assert isinstance(error, str) and "next state" in error
        assert counts["steps"] > 0
    else:
        assert packet == {"digit": digit}


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_bounded_point_and_exact_fallback(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    for source, digit in ((123456789110, 9), (123456789310, 7)):
        packet = _point_packet(python, source, 4, 4096, 4, "bounded")
        assert packet == {
            "digit": digit,
            "work": {
                "actions": 1,
                "source_reads": 5,
                "guard_reads": 1,
                "cones": 0,
                "endpoints": 0,
                "steps": 0,
            },
        }
    fallback = _point_packet(python, 123456789100, 4, 4096, 0, "bounded")
    assert fallback["digit"] == 7
    assert fallback["work"] == {
        "actions": 0,
        "source_reads": 0,
        "guard_reads": 1,
        "cones": 1,
        "endpoints": 1,
        "steps": 4,
    }
    cli = subprocess.run(
        console_command(
            python,
            "5rev10",
            "--seed",
            "123456789110",
            "--nth",
            "4",
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--spatial-band-start",
            "4",
            "--spatial-band-count",
            "1",
            "--format",
            "json",
        ),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
        env=installed_environment(),
    )
    assert json.loads(cli.stdout)["info"]["spatial.digit-band"]["digits"] == "9"


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_five_issued_h_band_cli(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    source = (
        "512966670"
        + "3" * 25
        + "2970" * 20
        + "202"
        + "1" * 25
        + ("7" + "33516483" * 50)[::-1]
    )
    changed = list(source)
    changed[129] = "2"
    for word in (source, "".join(changed)):
        seed = int(word[::-1])
        value = seed
        for _ in range(12):
            value = 5 * int(str(value)[::-1])
        expected = str(value)[::-1][114:135]
        for enabled in (False, True):
            env = installed_environment()
            if enabled:
                env["NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"] = "1"
            else:
                env.pop("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", None)
            run = subprocess.run(
                console_command(
                    python,
                    "5rev10",
                    "--seed",
                    str(seed),
                    "--nth",
                    "12",
                    "--no-value",
                    "--max-state-bits",
                    "8192",
                    "--info",
                    "spatial.digit-band",
                    "--info",
                    "metrics",
                    "--spatial-band-start",
                    "114",
                    "--spatial-band-count",
                    "21",
                    "--format",
                    "json",
                ),
                cwd=tmp_path,
                capture_output=True,
                text=True,
                timeout=30,
                check=True,
                env=env,
            )
            packet = json.loads(run.stdout)["info"]
            assert packet["spatial.digit-band"]["digits"] == expected
            construction = packet["metrics"]["execution_metrics"]["construction"]
            work = dict(construction.get("five_reverse_work", []))
            assert work.get("issued_h_band_hits", 0) == int(enabled)
            if enabled:
                assert work["issued_h_band_work"] > 21
                assert not work.get("issued_h_band_fallbacks", 0)
