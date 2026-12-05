"""Installed physical-field controls for the bounded H moving cut."""

from __future__ import annotations

import json
import os
import subprocess
from typing import Any, cast

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command

pytestmark = pytest.mark.validation


def _field(
    seed: int,
    generation: int,
    places: int,
    expected_exit: int = 0,
    extra: tuple[str, ...] = (),
) -> dict[str, Any]:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("set NUMBER_COMPILER_INSTALLED_PYTHON to an installed wheel")
    environment = installed_environment()
    completed = subprocess.run(
        console_command(
            python,
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            str(generation),
            "--no-value",
            "--info",
            "arithmetic.modular",
            "--arithmetic-modular-kind",
            "digit-field",
            "--arithmetic-modular-places",
            str(places),
            "--format",
            "json",
            *extra,
        ),
        check=False,
        capture_output=True,
        text=True,
        timeout=30,
        env=environment,
    )
    assert completed.returncode == expected_exit, completed.stderr
    packet = json.loads(completed.stdout)
    return cast(
        dict[str, Any], packet["info"]["arithmetic.modular"]["views"]["digit-field"]
    )


@pytest.mark.parametrize(("seed", "residue"), ((1, 25), (196, 175), (205, 175)))
def test_installed_large_field_retains_bounded_refusal(seed: int, residue: int) -> None:
    two = _field(seed, 9967, 2)
    assert two["status"] == "available"
    assert two["value"]["field_residue"] == residue
    assert two["value"]["source_occurrences_materialized"] is False
    three = _field(seed, 9967, 3, expected_exit=3)
    assert three["status"] == "unavailable"
    assert three["value"]["reason"] == "physical low band exceeds the source budget"


def test_installed_third_place_distinguishes_equal_mod225() -> None:
    two, eleven = _field(2, 1, 3), _field(11, 1, 3)
    assert two["status"] == eleven["status"] == "available"
    assert two["value"]["field_residue225"] == eleven["value"]["field_residue225"] == 50
    assert (two["value"]["field_residue"], eleven["value"]["field_residue"]) == (
        50,
        275,
    )


@pytest.mark.parametrize(("generation", "residue"), ((183, 550), (184, 50)))
def test_installed_trailing_five_field_obeys_step_cap(
    generation: int, residue: int
) -> None:
    field = _field(196, generation, 3)
    assert field["status"] == "available"
    assert field["value"]["field_residue"] == residue
    assert field["value"]["source_occurrences_materialized"] is False
    limited = _field(196, generation, 3, 3, ("--max-steps", str(generation - 1)))
    assert limited["status"] == "unavailable"
