"""Installed native cones retain exact finite fringes and fail back safely."""

import json
import subprocess
from pathlib import Path
from typing import Any, Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_rotor_cones(
    multiplier: int, mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("installed_rotor_probe.py")
    result = subprocess.run(
        fixture_command(
            installed_interpreter(mode),
            fixture,
            "--multiplier",
            str(multiplier),
            "--mode",
            mode,
            "--case",
            "cones",
            "--cache",
            "fresh",
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    packet = json.loads(result.stdout)
    if mode == "pure":
        assert packet == {"native": False}
        return
    assert packet["native"] is True
    assert len(packet["rows"]) == 10
    assert packet["zero_rows"] == [
        {"visits": 14784, "cone": 1, "comparisons": 256},
        {"visits": 14912, "cone": 1, "comparisons": 256},
    ]
    phase_good, phase_wrong = packet["phase_rows"]
    assert phase_good == {"visits": 100, "cone": 1, "comparisons": 16}
    assert phase_wrong["cone"] == 0
    assert phase_wrong["visits"] == 8 * 20 + 8 * 9 // 2
    for row in packet["rows"]:
        extra = row["extra"]
        if row["variant"] in ("valid", "left-fringe", "right-fringe"):
            assert row["cone"] == 1
            assert row["visits"] == 128 * 129 - 1984 + 256 * extra
            assert row["comparisons"] == 256
        else:
            assert row["cone"] == 0
            assert row["visits"] == 128 * (256 + 2 * extra) + 128 * 129 // 2


@pytest.mark.validation
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_source_route_enables_cones_only_on_request(
    multiplier: int, mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("installed_rotor_probe.py")
    env = installed_environment()
    command = fixture_command(
        installed_interpreter(mode),
        fixture,
        "--multiplier",
        str(multiplier),
        "--mode",
        mode,
        "--case",
        "rotor",
        "--cache",
        "fresh",
    )
    packets: list[dict[str, Any]] = []
    for enabled in (False, True):
        env.pop("NUMBER_COMPILER_EXPERIMENTAL_H_EDGE_CONES", None)
        if enabled:
            env["NUMBER_COMPILER_EXPERIMENTAL_H_EDGE_CONES"] = "1"
        result = subprocess.run(
            command,
            cwd=tmp_path,
            env=env,
            capture_output=True,
            text=True,
            check=True,
            timeout=60,
        )
        packets.append(json.loads(result.stdout))
    baseline, packet = packets
    assert baseline["sha256"] == packet["sha256"]
    assert baseline["counters"].get("reflected_h_rotor_cone_splices", 0) == 0
    counters = packet["counters"]
    if mode == "native":
        assert baseline["counters"]["reflected_h_rotor_edge_cells"] == 41024
        assert packet["calls"] == ["periodic_rotor_splice"]
        assert counters["reflected_h_rotor_cone_splices"] == 1
        assert counters.get("reflected_h_rotor_cone_fallbacks", 0) == 0
        assert counters["reflected_h_rotor_cone_halo_comparisons"] == 256
        assert counters["reflected_h_rotor_edge_cells"] == 14528
    else:
        assert "periodic_rotor_splice" not in packet["calls"]
        assert counters.get("reflected_h_rotor_cone_splices", 0) == 0


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_zero_fringe_source_uses_native_cone(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    from tests.support.periodic_rotor_source import five_zero_fringe_seed

    seed, _cells = five_zero_fringe_seed()
    fixture = Path(__file__).with_name("installed_rotor_probe.py")
    env = installed_environment()
    env["NUMBER_COMPILER_EXPERIMENTAL_H_EDGE_CONES"] = "1"
    result = subprocess.run(
        fixture_command(
            installed_interpreter(mode),
            fixture,
            "--multiplier",
            "5",
            "--mode",
            mode,
            "--case",
            "source-zero-fringe",
            "--cache",
            "fresh",
            "--seed",
            str(seed),
        ),
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    packet = json.loads(result.stdout)
    counters = packet["counters"]
    if mode == "native":
        assert packet["calls"] == ["periodic_rotor_splice"]
        assert counters["reflected_h_periodic_plan_preparations"] == 1
        assert counters["reflected_h_periodic_plan_reuses"] == 1
        assert counters["reflected_h_rotor_inlet_cells"] == 132
        assert counters["reflected_h_rotor_source_cells"] == 259
        assert counters["reflected_h_rotor_cone_splices"] == 1
        assert counters["reflected_h_rotor_cone_halo_comparisons"] == 256
        assert counters["reflected_h_rotor_edge_cells"] == 14656
    else:
        assert "periodic_rotor_splice" not in packet["calls"]
        assert counters.get("reflected_h_rotor_cone_splices", 0) == 0
