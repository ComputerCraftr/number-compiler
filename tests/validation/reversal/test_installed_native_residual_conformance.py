"""Check every joined return phase through installed native and pure wheels."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
@pytest.mark.parametrize(
    "atlas", (False, True), ids=("default-budget", "clipped-atlas")
)
def test_installed_joined_residuals_cover_all_odd_phases(
    mode: Literal["pure", "native"], atlas: bool, tmp_path: Path
) -> None:
    installed = installed_interpreter(mode)
    result = subprocess.run(
        fixture_command(
            installed,
            Path(__file__).with_name("native_residual_conformance_fixture.py"),
            mode,
            *(["atlas"] if atlas else []),
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=55,
        check=True,
    )
    evidence = json.loads(result.stdout)
    assert evidence["mode"] == mode and evidence["phases"] == 864
    assert (
        evidence["native_residuals"] >= 1600
        if mode == "native"
        else evidence["native_residuals"] == 0
    )
    assert (evidence["clipped_calls"] > 0) == (atlas and mode == "native")
