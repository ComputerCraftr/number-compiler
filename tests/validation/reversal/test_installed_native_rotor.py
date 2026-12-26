"""Installed physical endpoints exercise one source-bound rotor splice."""

import hashlib
import json
import subprocess
from pathlib import Path
from typing import Literal, cast

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
)


@pytest.mark.validation
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    ("case", "cache"),
    (("rotor", "fresh"), ("rotor", "polluted"), ("short", "fresh"), ("miss", "fresh")),
)
def test_installed_rotor_and_console(
    multiplier: int,
    mode: Literal["native", "pure"],
    case: str,
    cache: str,
    tmp_path: Path,
) -> None:
    python = installed_interpreter(mode)
    fixture = Path(__file__).with_name("installed_rotor_probe.py")
    probe = subprocess.run(
        fixture_command(
            python,
            fixture,
            "--multiplier",
            str(multiplier),
            "--mode",
            mode,
            "--case",
            case,
            "--cache",
            cache,
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    packet = cast(dict[str, object], json.loads(probe.stdout))
    calls = packet["calls"]
    assert type(calls) is list
    if mode == "native" and case == "rotor":
        assert calls == ["periodic_rotor_splice"]
        counters = cast(dict[str, int], packet["counters"])
        assert counters["reflected_h_rotor_splices"] == 1
        assert counters["reflected_h_rotor_compositions"] == 8
        assert counters["reflected_h_cyclic_native_skipped"] == 127
        # The prepared inlet is shared by admission and execution.
        # Each packed cell owns two decimal digits of the 300 motifs.
        assert counters["reflected_h_periodic_plan_preparations"] == 1
        assert counters["reflected_h_periodic_plan_reuses"] == 1
        assert counters["reflected_h_rotor_inlet_cells"] == 600
        assert counters["reflected_h_rotor_period_comparisons"] == 607
        assert counters["reflected_h_rotor_source_cells"] == 258
        assert counters["reflected_h_rotor_edge_cells"] == 41024
        assert counters["reflected_h_rotor_stack_array_bytes"] == 8288
        assert counters["reflected_h_rotor_witness_comparisons"] == 8
    else:
        assert "periodic_rotor_splice" not in calls
    motif = ("4158" if multiplier == 2 else "5148") if case != "miss" else "1234"
    ticks = 15 if case == "short" else 257
    env = installed_environment()
    env.pop("NUMBER_COMPILER_ENABLE_5REV10_NATIVE", None)
    env.update(
        NUMBER_COMPILER_ENABLE_NATIVE_REVERSE="1",
        NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE="1",
        NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5="1",
        NUMBER_COMPILER_EXPERIMENTAL_PERIODIC_ROTOR="1",
    )
    console = subprocess.run(
        console_command(
            python,
            f"{multiplier}rev10",
            "--seed",
            motif * 300,
            "--nth",
            str(ticks),
            "--max-state-bits",
            "50000",
        ),
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    assert (
        hashlib.sha256(console.stdout.strip().encode()).hexdigest() == packet["sha256"]
    )


@pytest.mark.validation
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("limit", ("state", "steps"))
def test_installed_rotor_preserves_first_budget_refusal(
    multiplier: int, mode: Literal["native", "pure"], limit: str, tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    motif = "4158" if multiplier == 2 else "5148"
    options = (
        ["--max-state-bits", "16", "--max-steps", "257"]
        if limit == "state"
        else ["--max-state-bits", "50000", "--max-steps", "256"]
    )
    env = installed_environment()
    env.pop("NUMBER_COMPILER_ENABLE_5REV10_NATIVE", None)
    env.update(
        NUMBER_COMPILER_ENABLE_NATIVE_REVERSE="1",
        NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE="1",
        NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5="1",
    )
    outputs: list[tuple[int, str, str]] = []
    for flag, walk in (("0", "0"), ("0", "1"), ("1", "0"), ("1", "1")):
        env["NUMBER_COMPILER_EXPERIMENTAL_PERIODIC_ROTOR"] = flag
        env["NUMBER_COMPILER_EXPERIMENTAL_H_INTERVAL_WALK"] = walk
        result = subprocess.run(
            console_command(
                python,
                f"{multiplier}rev10",
                "--seed",
                motif * 300,
                "--nth",
                "257",
                *options,
            ),
            cwd=tmp_path,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        outputs.append((result.returncode, result.stdout, result.stderr))
    assert all(result == outputs[0] for result in outputs)
    assert outputs[0][0] != 0


@pytest.mark.validation
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("interval_walk", (False, True))
def test_installed_rotor_distinct_checked_slp_fringes(
    multiplier: int, tmp_path: Path, interval_walk: bool
) -> None:
    fixture = Path(__file__).with_name("installed_rotor_probe.py")
    environment = installed_environment()
    environment["NUMBER_COMPILER_EXPERIMENTAL_H_INTERVAL_WALK"] = str(
        int(interval_walk)
    )
    result = subprocess.run(
        fixture_command(
            installed_interpreter("native"),
            fixture,
            "--multiplier",
            str(multiplier),
            "--mode",
            "native",
            "--case",
            "slp-fringes",
            "--cache",
            "fresh",
        ),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    packet = json.loads(result.stdout)
    stats = packet["stats"]
    tasks = stats.pop("source_walk_tasks")
    nodes = stats.pop("source_walk_nodes")
    digits = stats.pop("source_walk_digits")
    fallbacks = stats.pop("source_walk_fallbacks")
    point_digits = stats.pop("source_point_digits")
    if interval_walk:
        assert digits == 262 and fallbacks == point_digits == 0
        assert 0 < nodes <= tasks <= 8 * digits + 256
    else:
        assert tasks == nodes == digits == fallbacks == point_digits == 0
    assert packet == {
        "source_parts": [2, 2, 2],
        "source_length": 604,
        "output_length": 732,
        "full_literal_match": True,
        "native_calls": 1,
        "cap_refused_before_native": True,
        "stats": {
            "splices": 1,
            "compositions": 8,
            "source_cells": 262,
            "edge_visits": 41536,
            "witness_comparisons": 8,
        },
    }
