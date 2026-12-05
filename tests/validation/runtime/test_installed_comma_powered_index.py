"""Fresh-wheel checks for opt-in, source-qualified absolute Comma indices."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.comma.support.powered_index_cases import check_powered_packet
from tests.support.installed_wheel_fixture import console_command, installed_interpreter
from tests.validation.runtime.comma_decimal_source_cases import N

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_powered_index_matches_source_and_refuses_budget(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    command = console_command(
        interpreter,
        "a367620",
        "--nth",
        str(N + 1230),
        "--info",
        "metrics",
        "--format",
        "json",
    )
    plain = installed_environment()
    plain.pop("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", None)
    enabled = {**plain, "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "1"}

    def run(
        arguments: list[str], environment: dict[str, str]
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            arguments,
            cwd=tmp_path,
            env=environment,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )

    short = console_command(
        interpreter,
        "a367620",
        "--nth",
        "20000",
        "--info",
        "metrics",
        "--format",
        "json",
    )
    short_default = run(short, plain)
    short_enabled = run(short, enabled)
    assert short_default.returncode == short_enabled.returncode == 0
    short_expected = json.loads(short_default.stdout)
    short_actual = json.loads(short_enabled.stdout)
    assert short_actual == short_expected
    assert short_actual["value"] == "1039404"
    assert (
        short_actual["info"]["metrics"]["execution_metrics"]["comma"][
            "index_round_decodes"
        ]
        == 2
    )

    default = run(command, plain)
    powered = run(command, enabled)
    assert default.returncode == powered.returncode == 0
    expected, actual = json.loads(default.stdout), json.loads(powered.stdout)
    rounds, cycles, operations = check_powered_packet(expected, actual)
    assert cycles == 1
    assert rounds == 1239
    assert operations > 0

    refused = run([*command, "--max-comma-work", "50"], enabled)
    assert refused.returncode == 2
    assert not refused.stdout
    assert "comma construction exceeds --max-comma-work" in refused.stderr
