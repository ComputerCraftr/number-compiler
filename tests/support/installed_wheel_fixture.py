"""Run a fixture against the installed wheel selected by the guarded runner."""

import os
import subprocess
from pathlib import Path
from typing import Literal

import pytest


def run_installed_wheel_fixture(fixture: Path, mode: Literal["native", "pure"]) -> None:
    setting = (
        "NUMBER_COMPILER_INSTALLED_PYTHON"
        if mode == "native"
        else "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"
    )
    installed = os.environ.get(setting)
    if not installed:
        pytest.skip(f"requires {mode} wheel")
    subprocess.run([installed, "-I", str(fixture), mode], check=True)
