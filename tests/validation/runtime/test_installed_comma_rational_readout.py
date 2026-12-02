"""First-wrap rational decimal cuts through installed source-cycle owners."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter
from tests.validation.runtime.comma_decimal_source_cases import (
    N,
    cartier_case,
    first_wrap_cases,
    rational_operand_motif,
    repeated_motif_case,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_first_wrap_rational_cuts(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    cases = (
        *first_wrap_cases(),
        repeated_motif_case("99991"),
        repeated_motif_case("987654"),
        cartier_case(),
    )
    fixture = Path(__file__).with_name("comma_rational_readout_fixture.py")
    environment = installed_environment()
    environment["NUMBER_COMPILER_ENABLE_COMMA_RATIONAL"] = "1"
    completed = subprocess.run(
        fixture_command(interpreter, fixture),
        input=json.dumps(
            {
                "cases": [(str(index), str(value)) for index, value in cases],
                "actions": [
                    tuple(map(str, rational_operand_motif())),
                    tuple(map(str, rational_operand_motif(changed=True))),
                    tuple(map(str, rational_operand_motif(low_digit=1))),
                ],
                "adjacent": [
                    str(N + int("9876543212345678" * 8) * 10**64 + 5 * 10**63 + 1000),
                    str(N + int("9876543212345678" * 8) * 10**64 + 10**63 + 1000),
                    str(
                        N
                        + int("9876543212345678" * 8) * 10**64
                        + 5 * 10**63
                        + 1000
                        + 10**130
                    ),
                ],
            }
        ),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        timeout=55,
        check=True,
    )
    results = json.loads(completed.stdout)
    assert len(results) == len(cases)
    assert all(work.get("comma_decimal_rational_admissions", 0) > 0 for work in results)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_comma_renders_checked_input_motif(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    from tests.support.installed_wheel_fixture import console_command

    python = installed_interpreter(mode)
    index, expected = rational_operand_motif()
    result = subprocess.run(
        console_command(
            python,
            "comma",
            "--nth",
            str(index),
            "--format",
            "json",
            "--info",
            "metrics",
        ),
        cwd=tmp_path,
        env={**installed_environment(), "NUMBER_COMPILER_ENABLE_COMMA_RATIONAL": "1"},
        capture_output=True,
        text=True,
        timeout=20,
        check=True,
    )
    response = json.loads(result.stdout)
    assert response["value"] == str(expected)
    metrics = response["info"]["metrics"]["execution_metrics"]["comma"]
    assert metrics["decimal_rational_action_builds"] == 1
    assert "writer_completions" not in metrics
