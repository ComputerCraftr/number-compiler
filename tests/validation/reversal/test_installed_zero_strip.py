"""Check that the installed strip flag preserves ordinary CLI geometry."""

import json
import subprocess
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.reverse_add.support.reverse_add_source_data import (
    literal_reverse_multiply,
)
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
)


@pytest.mark.validation
@pytest.mark.parametrize("multiplier,ticks", [(2, 4096), (5, 1024)])
def test_zero_strip_flag_preserves_default_cli(
    multiplier: int, ticks: int, tmp_path: Path
) -> None:
    python = installed_interpreter("native")
    fixture = Path(__file__).with_name("installed_side6_fixture.py")
    seed = "19673482"
    args = (
        f"{multiplier}rev10",
        "--seed",
        seed,
        "--nth",
        str(ticks),
        "--max-state-bits",
        "32768",
        "--format",
        "json",
    )
    expected = literal_reverse_multiply(seed, multiplier, ticks)
    for enabled in ("0", "1"):
        env = installed_environment()
        env["NUMBER_COMPILER_ENABLE_ZERO_STRIP"] = enabled
        for command in (
            console_command(python, *args),
            fixture_command(python, fixture, *args),
        ):
            result = subprocess.run(
                command,
                cwd=tmp_path,
                env=env,
                check=True,
                text=True,
                capture_output=True,
                timeout=60,
            )
            assert json.loads(result.stdout)["value"] == expected
        _, marker, raw = result.stderr.rpartition("ZERO_STRIP_RECEIPTS ")
        assert marker
        counts = json.loads(raw)
        print(multiplier, enabled, counts)
        assert counts and not any(counts), counts
