"""Exercise the joined odd return and first unsafe cut in installed wheels."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_finite_odd_return(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    for entry, tail, horizon, endpoint, first_unsafe in (
        (console_command, "53/108", "2", "17/48", None),
        (module_command, "12/25", "3", "33/100", 3),
    ):
        process = subprocess.run(
            entry(
                interpreter,
                "antihydra",
                "--nth",
                "2",
                "--no-value",
                "--format",
                "json",
                "--info",
                "safety.ledger",
                "--safety-ledger-detail",
                "finite-safety",
                "--fractional-tail",
                tail,
                "--safety-horizon",
                horizon,
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            check=True,
            timeout=15,
        )
        packet = json.loads(process.stdout)
        safety = packet["info"]["safety.ledger"]["views"]["finite-safety"]["value"]
        assert safety["centered_source"] == 17
        assert safety["completed_ticks"] == 2
        assert safety["integer_endpoint"] == 39
        assert safety["fractional_endpoint"] == endpoint
        assert safety["first_unsafe_tick"] == first_unsafe
        assert safety["physical_continuation_authorized"] is False


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_finite_windows_and_blank_ports(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("finite_window_installed_fixture.py")
    subprocess.run(
        fixture_command(installed_interpreter(mode), fixture),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=15,
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_range_and_physical_cut_cli(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    for entry in (console_command, module_command):
        for tick, name, args, expected in (
            (
                3,
                "safety.seed-range",
                ("--seed-bits", "3"),
                {"positive_count": 4, "seeds": [1, 4, 5, 6]},
            ),
            (
                9,
                "arithmetic.borrow-span",
                ("--borrow-cut", "9", "--borrow-width", "3"),
                {
                    "borrow_out": 1,
                    "raw_carry_in": 2,
                    "raw_carry_out": 6,
                    "correction_carry_in": 3,
                    "correction_carry_out": 4,
                },
            ),
        ):
            completed = subprocess.run(
                entry(
                    interpreter,
                    "antihydra",
                    "--nth",
                    str(tick),
                    "--no-value",
                    "--info",
                    name,
                    *args,
                    "--format",
                    "json",
                ),
                cwd=tmp_path,
                env=installed_environment(),
                capture_output=True,
                text=True,
                timeout=15,
                check=True,
            )
            value = json.loads(completed.stdout)["info"][name]
            assert all(value[key] == field for key, field in expected.items())


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_seed_exclusion(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    for entry, limit in ((console_command, 76), (module_command, 75)):
        args = entry(
            interpreter,
            "antihydra",
            "--nth",
            "46",
            "--seed-bits",
            "32",
            "--exit-limit",
            str(limit),
            "--info",
            "safety.seed-exclusion",
            "--no-value",
            "--format",
            "json",
        )
        result = subprocess.run(
            args,
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        assert result.returncode == (0 if limit == 76 else 3)
        packet = json.loads(result.stdout)["info"]["safety.seed-exclusion"]
        assert packet["positive_count"] == 11906 and packet["first_exit"] == 47
        assert packet["all_excluded"] is (limit == 76)
        if limit == 76:
            assert (packet["last_exit"], packet["last_seed"], packet["unresolved"]) == (
                76,
                3097089134,
                0,
            )
        else:
            assert packet["unresolved"] > 0
        if mode == "native":
            assert packet["packed_bytes"] == 8 * 17408
            assert packet["raw_hits"] == 18529
            assert packet["atlas_setup"] == 256 * 8
            assert 0 < packet["atlas_jumps"] < packet["atlas_probes"]
            assert packet["scalar_steps"] > 0
            assert (
                packet["atlas_setup"] + packet["atlas_probes"]
                < 8 * packet["atlas_jumps"]
            )
        else:
            assert packet["continuation_steps"] > 0
        refused = subprocess.run(
            [*args, "--max-observer-terms", str(packet["work_units"] - 1)],
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
        )
        assert refused.returncode == 2
        assert json.loads(refused.stdout)["status"] == "budget_exhausted"


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    ("bits", "depth", "expected"),
    [(28, 46, (722, 47, 61, 119104516, 0)), (32, 50, (3657, 51, 76, 3097089134, 0))],
)
def test_installed_seed_exclusion_masked_window(
    mode: Literal["native", "pure"],
    tmp_path: Path,
    bits: int,
    depth: int,
    expected: tuple[int, ...],
) -> None:
    interpreter = installed_interpreter(mode)
    for entry in (console_command, module_command):
        args = entry(
            interpreter,
            "antihydra",
            "--nth",
            str(depth),
            "--seed-bits",
            str(bits),
            "--exit-limit",
            "190",
            "--info",
            "safety.seed-exclusion",
            "--no-value",
            "--format",
            "json",
        )
        result = subprocess.run(
            args,
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=True,
        )
        packet = json.loads(result.stdout)["info"]["safety.seed-exclusion"]
        assert (
            packet["positive_count"],
            packet["first_exit"],
            packet["last_exit"],
            packet["last_seed"],
            packet["unresolved"],
        ) == expected
        if mode == "native":
            assert packet["split"] == (depth - 6) // 2
            assert packet["right_prefixes"] > 0
            assert packet["kneading_setup"] > 0
            assert packet["bucket_inspections"] >= packet["raw_hits"]
            assert packet["occupied_buckets"] > 0
            assert packet["bucket_scratch_bytes"] > 0
        refused = subprocess.run(
            [*args, "--max-observer-terms", str(packet["work_units"] - 1)],
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
        )
        assert refused.returncode == 2
        assert json.loads(refused.stdout)["status"] == "budget_exhausted"


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_seed_exclusion_last_exit_boundary(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    for limit, expected in ((60, False), (61, True)):
        result = subprocess.run(
            console_command(
                interpreter,
                "antihydra",
                "--nth",
                "46",
                "--seed-bits",
                "28",
                "--exit-limit",
                str(limit),
                "--info",
                "safety.seed-exclusion",
                "--no-value",
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        assert result.returncode == (0 if expected else 3)
        packet = json.loads(result.stdout)["info"]["safety.seed-exclusion"]
        assert packet["positive_count"] == 722
        assert packet["all_excluded"] is expected
        if expected:
            assert (packet["last_exit"], packet["last_seed"], packet["unresolved"]) == (
                61,
                119104516,
                0,
            )
        else:
            assert packet["unresolved"] > 0
            assert packet["last_observed_exit"] < 61
            assert "last_exit" not in packet
