"""Installed graph requests preserve source and fractional admission."""

import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.antihydra.support.mahler_graph_cli import (
    WIDE_GRAPH_ARGS,
    assert_wide_graph_source_refusal,
)
from tests.support.installed_wheel_fixture import console_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_wide_graph_refuses_uncovered_source(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    result = subprocess.run(
        console_command(python, *WIDE_GRAPH_ARGS),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert result.returncode == 3
    assert_wide_graph_source_refusal(result.stdout)

    refused = subprocess.run(
        console_command(python, *WIDE_GRAPH_ARGS, "--max-observer-terms", "4096"),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert refused.returncode == 2
    assert "precision budget" in refused.stderr
