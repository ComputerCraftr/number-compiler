"""The zero-source dyadic receiver executes through installed entry points."""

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
def test_installed_zero_dyadic_residue_has_no_source_image(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    flags = (
        "reverse-add",
        "--seed",
        "0",
        "--nth",
        "65536",
        "--no-value",
        "--info",
        "arithmetic.modular",
        "--arithmetic-modular-kind",
        "dyadic",
        "--arithmetic-dyadic-bits",
        "18",
        "--info",
        "metrics",
        "--format",
        "json",
    )
    for entry in (console_command, module_command):
        result = subprocess.run(
            entry(interpreter, *flags),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        packet = json.loads(result.stdout)
        assert packet["value"] is None
        assert packet["info"]["arithmetic.modular"]["views"]["dyadic"]["value"] == {
            "modulus": 262144,
            "residue": 0,
        }
        execution = packet["info"]["metrics"]["execution_metrics"]
        assert execution["observations"]["reverse_q19_dyadic_zero_source_reads"] == 1
        assert "construction" not in execution

    api = subprocess.run(
        fixture_command(
            interpreter, Path(__file__).with_name("q19_zero_residue_fixture.py")
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    assert not api.stdout and not api.stderr
