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
    )

    def run(*extra: str, horizon: int = 7) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            console_command(installed_interpreter(mode), *args, str(horizon), *extra),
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
    assert not text_result.stdout
    assert json.loads(text_result.stderr)["safety.seed-exclusion"] == packet
    assert packet["last_observed_exit"] == 6 and "last_exit" not in packet
    at_depth = run("--format", "json", horizon=3)
    assert at_depth.returncode == 3
    initial = json.loads(at_depth.stdout)["info"]["safety.seed-exclusion"]
    assert initial["undecided"] == 4
    assert not {
        "first_exit",
        "last_seed",
        "last_observed_exit",
        "last_exit",
        "certified_worst_case_exit",
    }.intersection(initial)
    complete = run("--format", "json", horizon=12)
    assert complete.returncode == 0
    final = json.loads(complete.stdout)["info"]["safety.seed-exclusion"]
    assert final["completion"] == "complete" and final["undecided"] == 0
    assert final["certified_worst_case_exit"] == final["last_exit"] == 12
    assert final["excluded_through_horizon"] == 7
    mixed = run("--format", "json", "--info", "safety.seed-count")
    assert mixed.returncode == 3
    info = json.loads(mixed.stdout)["info"]
    assert info["safety.seed-exclusion"] == packet
    assert info["safety.seed-count"]["positive_count"] == 4
    assert info["safety.seed-count"]["status"] == "available"
    capped = run(
        "--format", "json", "--info", "safety.seed-count", "--max-observer-terms", "1"
    )
    assert capped.returncode == 2
    refusal = json.loads(capped.stdout)
    assert set(refusal) == {"status", "error"}
    assert refusal["status"] == "budget_exhausted"
    assert refusal["error"]["message"]
    text_refusal = run("--max-observer-terms", "1")
    assert text_refusal.returncode == 2 and not text_refusal.stdout
    assert "number-compiler:" in text_refusal.stderr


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
    assert refused.returncode == 2
    result = json.loads(refused.stdout)
    assert result["status"] == "budget_exhausted"
    assert "info" not in result and "value" not in result
    invalid = run(*base, "--seed-bits", "-1")
    assert invalid.returncode != 0
    assert (
        not invalid.stdout
        or json.loads(invalid.stdout).get("status") != "budget_exhausted"
    )
