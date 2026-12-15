"""Exercise the joined odd return and first unsafe cut in installed wheels."""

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
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_finite_odd_return(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    for entry, tail, horizon, endpoint, first_unsafe in (
        (console_command, "53/108", "2", "17/48", None),
        (module_command, "12/25", "3", "33/100", 3),
    ):
        process = subprocess.run(
            entry(
                interpreter,
                "antihydra",
                "--nth",
                "2",
                "--no-value",
                "--format",
                "json",
                "--info",
                "safety.ledger",
                "--safety-ledger-detail",
                "finite-safety",
                "--fractional-tail",
                tail,
                "--safety-horizon",
                horizon,
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            check=True,
            timeout=15,
        )
        packet = json.loads(process.stdout)
        safety = packet["info"]["safety.ledger"]["views"]["finite-safety"]["value"]
        assert safety["centered_source"] == 17
        assert safety["completed_ticks"] == 2
        assert safety["integer_endpoint"] == 39
        assert safety["fractional_endpoint"] == endpoint
        assert safety["first_unsafe_tick"] == first_unsafe
        assert safety["physical_continuation_authorized"] is False


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_finite_windows_and_blank_ports(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("finite_window_installed_fixture.py")
    subprocess.run(
        fixture_command(installed_interpreter(mode), fixture),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=15,
    )
