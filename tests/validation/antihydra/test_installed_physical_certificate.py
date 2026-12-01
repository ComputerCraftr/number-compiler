"""Validate the proof-bound finite physical result in an installed wheel."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_physical_certificate(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("antihydra_physical_installed_fixture.py")
    completed = subprocess.run(
        fixture_command(installed_interpreter(mode), fixture),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=20,
    )
    result = json.loads(completed.stdout)
    assert (result["index"], result["value"], result["head"], result["ticks"]) == (
        3,
        27,
        17,
        419,
    )
    assert result["proof_theorem"] == (
        "Antihydra_Physical_Release.antihydra_blank_physical_three"
    )
