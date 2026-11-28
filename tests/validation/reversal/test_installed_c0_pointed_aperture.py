"""Installed C0 point acquisition uses the same bounded native/pure contract."""

import os
import subprocess
from pathlib import Path

import pytest


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_c0_pointed_aperture(mode: str) -> None:
    setting = (
        "NUMBER_COMPILER_INSTALLED_PYTHON"
        if mode == "native"
        else "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"
    )
    installed = os.environ.get(setting)
    if not installed:
        pytest.skip(f"requires {mode} wheel")
    subprocess.run(
        [
            installed,
            "-I",
            str(Path(__file__).with_name("c0_pointed_aperture_fixture.py")),
            mode,
        ],
        check=True,
    )
