"""Compare a profiled installed command with its ordinary console result."""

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
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("family", ("2rev10", "5rev10"))
def test_installed_padded_cone_probe(
    mode: Literal["native", "pure"], family: str, tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    args = (family, "--seed", "196", "--nth", "128", "--format", "json")

    def invoke(command: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            command,
            check=True,
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=60,
        )

    normal = invoke(console_command(python, *args))
    fixture = Path(__file__).with_name("installed_zero_strip_owner_fixture.py")
    observed = invoke(fixture_command(python, fixture, *args))
    assert json.loads(observed.stdout) == json.loads(normal.stdout)
    _, marker, raw = observed.stderr.rpartition("PADDED_CONE_WORK ")
    assert marker
    counts = json.loads(raw)
    assert set(counts) == {"padded_slp", "padded_scalar", "advance_blocks"}
    assert all(type(count) is int and count >= 0 for count in counts.values())
