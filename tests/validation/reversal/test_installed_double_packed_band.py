"""Verify packed 2rev10 suffix bands through installed entry points."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("entry", ("console", "module"))
def test_installed_packed_suffix_band(
    mode: Literal["native", "pure"],
    entry: Literal["console", "module"],
    tmp_path: Path,
) -> None:
    python = installed_interpreter(mode)
    make_command = console_command if entry == "console" else module_command
    for tick in (9967, 10543, 11119, 11695):
        command = make_command(
            python,
            "2rev10",
            "--seed",
            "1",
            "--nth",
            str(tick),
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--spatial-band-start",
            "413",
            "--spatial-band-count",
            "3",
            "--format",
            "json",
        )
        result = subprocess.run(
            command,
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=True,
        )
        packet = json.loads(result.stdout)
        band = packet["info"]["spatial.digit-band"]
        assert packet["value"] is None
        assert (band["digits"], band["order"], band["radix"]) == (
            "867",
            "units-first",
            10,
        )
