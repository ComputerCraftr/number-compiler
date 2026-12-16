"""Installed CLI controls for finite incompleteness and budget refusal."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_incomplete_exclusion_and_text(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    args = (
        "antihydra",
        "--nth",
        "3",
        "--seed-bits",
        "3",
        "--no-value",
        "--info",
        "safety.seed-exclusion",
        "--exit-limit",
        "7",
    )

    def run(*extra: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            console_command(installed_interpreter(mode), *args, *extra),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=20,
            check=False,
        )

    result = run("--format", "json")
    assert result.returncode == 3
    packet = json.loads(result.stdout)["info"]["safety.seed-exclusion"]
    assert packet["status"] == "unknown"
    assert packet["completion"] == "incomplete"
    assert packet["total_positive_seeds"] == 7
    assert packet["initial_depth_survivors"] == 4
    assert packet["excluded_through_horizon"] == 5
    assert packet["undecided"] == 2
    assert packet["continuation_horizon"] == 7
    assert "certified_worst_case_exit" not in packet
    text_result = run()
    assert text_result.returncode == 3
    assert "incomplete" in text_result.stdout
    assert "undecided" in text_result.stdout


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_json_budget_and_invalid_flags(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    def run(*args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            console_command(installed_interpreter(mode), *args),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )

    base = (
        "antihydra",
        "--nth",
        "66",
        "--seed-bits",
        "44",
        "--no-value",
        "--info",
        "safety.seed-count",
        "--format",
        "json",
    )
    exact = run(*base, "--max-observer-terms", "955043")
    assert exact.returncode == 0
    assert (
        json.loads(exact.stdout)["info"]["safety.seed-count"]["positive_count"]
        == 156135
    )
    refused = run(*base, "--max-observer-terms", "955042")
    assert refused.returncode != 0
    result = json.loads(refused.stdout)
    assert result["status"] == "budget_exhausted"
    assert "info" not in result and "value" not in result
    invalid = run(*base, "--seed-bits", "-1")
    assert invalid.returncode != 0
    assert (
        not invalid.stdout
        or json.loads(invalid.stdout).get("status") != "budget_exhausted"
    )
