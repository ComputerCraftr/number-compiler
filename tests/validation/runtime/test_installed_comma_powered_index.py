"""Fresh-wheel checks for opt-in, source-qualified absolute Comma indices."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.comma.support.powered_index_cases import check_powered_packet
from tests.support.installed_wheel_fixture import (
    assert_budget_refusal,
    console_command,
    fixture_command,
    installed_interpreter,
)
from tests.validation.runtime.comma_decimal_source_cases import N

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_powered_index_matches_source_and_refuses_budget(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    command = console_command(
        interpreter,
        "a367620",
        "--nth",
        str(N + 1230),
        "--info",
        "metrics",
        "--format",
        "json",
    )
    plain = installed_environment()
    plain.pop("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", None)
    plain.pop("NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC", None)
    enabled = {**plain, "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "1"}

    def run(
        arguments: list[str], environment: dict[str, str]
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            arguments,
            cwd=tmp_path,
            env=environment,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )

    short = console_command(
        interpreter,
        "a367620",
        "--nth",
        "20000",
        "--info",
        "metrics",
        "--format",
        "json",
    )
    short_default = run(short, plain)
    short_enabled = run(short, enabled)
    assert short_default.returncode == short_enabled.returncode == 0
    short_expected = json.loads(short_default.stdout)
    short_actual = json.loads(short_enabled.stdout)
    assert short_actual == short_expected
    assert short_actual["value"] == "1039404"
    assert (
        short_actual["info"]["metrics"]["execution_metrics"]["comma"][
            "index_round_decodes"
        ]
        == 2
    )

    legacy = {**plain, "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "0"}
    default = run(command, legacy)
    packing = {**enabled, "NUMBER_COMPILER_ENABLE_NATIVE_COMMA": "1"}
    powered = run(command, packing)
    assert default.returncode == powered.returncode == 0
    expected, actual = json.loads(default.stdout), json.loads(powered.stdout)
    rounds, cycles, operations = check_powered_packet(expected, actual)
    assert 0 <= cycles <= 1
    assert rounds <= 1
    assert operations > 0

    use_arc = {**packing, "NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC": "1"}
    arc_route = run(command, use_arc)
    assert arc_route.returncode == 0, arc_route.stderr
    arc_packet = json.loads(arc_route.stdout)
    arc_metrics = arc_packet["info"]["metrics"]["execution_metrics"]
    prior_reporting = actual["info"]["metrics"]["execution_metrics"]["reporting"]
    arcs = arc_metrics["comma"].pop("weighted_native_arcs", 0)
    assert (arcs > 0) == (mode == "native")
    reporting = arc_metrics["reporting"]
    assert reporting["captured_counter_items"] == prior_reporting[
        "captured_counter_items"
    ] + int(arcs > 0)
    reporting["captured_counter_items"] -= int(arcs > 0)
    assert arc_packet == actual

    refused = run([*command, "--max-comma-work", "50"], use_arc)
    assert_budget_refusal(refused, "comma construction exceeds --max-comma-work")

    clock_fixture = Path(__file__).with_name("comma_powered_clock_installed_fixture.py")
    clock_checks = subprocess.run(
        fixture_command(interpreter, clock_fixture),
        input=json.dumps({"first_wrap_index": str(N), "mode": mode}),
        cwd=tmp_path,
        env=use_arc,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert clock_checks.returncode == 0, clock_checks.stderr
    clock_summary = json.loads(clock_checks.stdout)
    assert clock_summary["legacy_clock_packet_count"] == 14
    assert clock_summary["poisoned_admitted_clock_count"] == 4
    assert clock_summary["cold_default_boundary_controls"] >= 16

    value_checks = subprocess.run(
        fixture_command(interpreter, clock_fixture),
        input=json.dumps({"first_wrap_index": str(N), "mode": mode, "scope": "value"}),
        cwd=tmp_path,
        env=use_arc,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert value_checks.returncode == 0, value_checks.stderr
    value_summary = json.loads(value_checks.stdout)
    assert value_summary["poisoned_value_count"] == 5
    assert value_summary["weighted_arc_backend"] == mode


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_seed20_port_selection_survives_shared_cache_order(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    environment = installed_environment()
    environment["NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX"] = "1"
    environment["NUMBER_COMPILER_ENABLE_NATIVE_COMMA"] = "1"
    environment["NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC"] = "1"
    fixture = Path(__file__).with_name("comma_powered_clock_installed_fixture.py")
    result = subprocess.run(
        fixture_command(interpreter, fixture),
        input=json.dumps({"first_wrap_index": str(N), "mode": mode, "scope": "seed20"}),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    summary = json.loads(result.stdout)
    assert summary["seed20_ordered_port_checks"] == 20
    assert len(summary["banks"]) == 2
    assert all(bank["cross_exponent_prefix_hit"] for bank in summary["banks"])
    assert all(
        bank["cross_exponent_prefix_arc_compositions_avoided"] > 0
        for bank in summary["banks"]
    )


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_compressed_wraps_fit_default_budget(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("comma_powered_clock_installed_fixture.py")
    result = subprocess.run(
        fixture_command(installed_interpreter(mode), fixture),
        input=json.dumps(
            {"first_wrap_index": str(N), "mode": mode, "scope": "compressed"}
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    peaks = json.loads(result.stdout)["peak_nodes"]
    assert len(peaks) == 4 and max(peaks) <= 131_072
