"""Exercise checked high-prefix reuse through installed native and pure wheels."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("source", ("rational", "root", "pi"))
@pytest.mark.parametrize("multiplier", (2, 3))
def test_installed_high_support_uses_checked_prefix(
    mode: Literal["native", "pure"], source: str, multiplier: int, tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("installed_xor_high_prefix_fixture.py")
    result = subprocess.run(
        fixture_command(
            installed_interpreter(mode),
            fixture,
            "--mode",
            mode,
            "--source",
            source,
            "--multiplier",
            str(multiplier),
        ),
        cwd=tmp_path,
        env=installed_environment(),
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )
    packet = json.loads(result.stdout)
    expected_reads = 3
    assert packet["reads"] == packet["checks"] == expected_reads
    assert packet["source_acquisitions"] > 0
    assert packet["producer_divmods"] > 0 and packet["checker_divmods"] > 0
    assert packet["native_calls"] == (1 if mode == "native" else 0)
    assert packet["floor"] == str(packet["integer"])
