"""Installed graph requests preserve source and fractional admission."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_wide_graph_refuses_uncovered_source(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    args = [
        "antihydra",
        "--nth",
        "0",
        "--no-value",
        "--format",
        "json",
        "--info",
        "temporal.macro",
        "--temporal-macro-kind",
        "graph-action",
        "--fractional-tail",
        f"1/{1 << 4103}",
        "--temporal-macro-copies",
        "2049",
    ]
    python = installed_interpreter(mode)
    result = subprocess.run(
        console_command(python, *args),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert result.returncode == 3
    packet = json.loads(result.stdout)
    action = packet["info"]["temporal.macro"]["views"]["graph-action"]
    assert action["status"] == "unavailable"
    assert action["value"]["requested_copies"] == 2049

    refused = subprocess.run(
        console_command(python, *args, "--max-observer-terms", "4096"),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert refused.returncode == 2
    assert "precision budget" in refused.stderr
