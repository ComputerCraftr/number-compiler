"""Run the selected phase consumer through both installed wheel modes."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.reverse_add.support.q19_tiles import U, V, physical_seed
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_selected_api_avoids_endpoint_and_tiles(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    fixture = Path(__file__).with_name("reversal_selected_phase_fixture.py")
    subprocess.run(
        fixture_command(python, fixture, physical_seed(U + V)),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_selected_physical_widths(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    options = ("--no-value", "--info", "arithmetic.hasse", "--format", "json")
    case_options = (
        (
            "2rev10",
            "--seed",
            "196",
            "--nth",
            "4096",
            "--hasse-channel",
            "birth",
            "--hasse-mask",
            "5",
            "--cartier-forbidden",
            "16",
        ),
        ("5rev10", "--seed", "1000", "--nth", "2"),
        ("reverse-add", "--seed", "599", "--nth", "2"),
        ("2rev10", "--seed", "1", "--nth-power10", "100"),
        ("reverse-add", "--seed", physical_seed(U + V), "--nth", "9"),
        ("5rev10", "--seed", "347001495410", "--nth", "7", "--hasse-mask", "6"),
        ("reverse-add", "--seed", "40", "--nth", "3", "--hasse-mask", "2"),
    )
    for index, (args, expected) in enumerate(
        zip(case_options, (3, 7, 1, 4, 5, None, None), strict=True)
    ):
        command = console_command if index % 2 == 0 else module_command
        result = subprocess.run(
            command(python, *args, *options),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        assert result.returncode == (3 if expected is None else 0), result.stderr
        packet = json.loads(result.stdout)
        assert packet["value"] is None
        observation = packet["info"]["arithmetic.hasse"]
        assert observation["physical_post_admission_steps"] == 0
        if expected is None:
            assert observation["status"] == "unavailable"
            assert "residue_mod9" not in observation
            assert observation["reason"]
        else:
            assert observation["status"] == "available"
            assert observation["residue_mod9"] == expected
        if args[0] == "2rev10":
            assert observation["physical_admission_steps"] == (16 if index == 0 else 9)
            assert observation["physical_admission_digits"] == (
                57 if index == 0 else 19
            )
        elif index == 1:
            assert observation["physical_admission_steps"] == 0
            assert observation["physical_admission_digits"] == 4
        elif index == 2:
            assert observation["physical_admission_steps"] == 0
            assert observation["source_port_layers"] == 2
        elif index == 4:
            assert observation["physical_admission_steps"] == 0
            assert observation["source_guard_nodes"] > 0


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_selected_phase_type_and_guards(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    query = (
        "reverse-add",
        "--seed",
        "40",
        "--nth",
        "3",
        "--no-value",
        "--info",
        "arithmetic.hasse",
    )
    valid = subprocess.run(
        module_command(
            python, *query, "--hasse-channel", "harmonic", "--format", "json"
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    observation = json.loads(valid.stdout)["info"]["arithmetic.hasse"]
    # Residues of 40, 44, and 88 are 4, 8, and 7. The weighted powers
    # are z^4, z^9, and z^9, whose sum in characteristic two is z^4.
    assert observation["hermite_coefficients"] == [0, 0, 0, 0, 1, 0]
    assert "residue_mod9" not in observation
    for args, reason in (
        (("--base", "2"), "decimal"),
        (("--hasse-mask", "2", "--cartier-forbidden", "2"), "overlap"),
    ):
        invalid = subprocess.run(
            console_command(python, *query, *args),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        assert invalid.returncode == 2
        assert reason in invalid.stderr
