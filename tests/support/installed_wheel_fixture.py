"""Launch installed wheel entry points with an isolated import environment."""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.guard_output import python_argv
from devtools.checks.installed_environment import installed_environment


def find_installed_interpreter(mode: Literal["native", "pure"]) -> str | None:
    """Return the configured wheel, leaving each caller's skip policy intact."""
    setting = (
        "NUMBER_COMPILER_INSTALLED_PYTHON"
        if mode == "native"
        else "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"
    )
    return os.environ.get(setting)


def installed_interpreter(mode: Literal["native", "pure"]) -> str:
    """Return the guarded runner's selected wheel or preserve its skip."""
    installed = find_installed_interpreter(mode)
    if not installed:
        pytest.skip(f"requires {mode} wheel")
    assert installed is not None
    return installed


def console_command(interpreter: str, *args: str) -> list[str]:
    """Address the installed console script through its wheel environment."""
    return [str(Path(interpreter).with_name("number-compiler")), *args]


def module_command(interpreter: str, *args: str) -> list[str]:
    """Run the package's module entry point in isolated interpreter mode."""
    return python_argv(
        "isolated", "-m", "number_compiler", *args, executable=interpreter
    )


def fixture_command(interpreter: str, fixture: Path, *args: str) -> list[str]:
    """Run a fixture in isolated interpreter mode against the selected wheel."""
    return python_argv("isolated", str(fixture), *args, executable=interpreter)


def run_installed_wheel_fixture(
    fixture: Path,
    mode: Literal["native", "pure"],
    *args: str,
    input_text: str | None = None,
) -> None:
    installed = installed_interpreter(mode)
    subprocess.run(
        fixture_command(installed, fixture, mode, *args),
        env=installed_environment(),
        input=input_text,
        text=True,
        check=True,
    )


def assert_budget_refusal(
    result: subprocess.CompletedProcess[str], message: str = "budget"
) -> None:
    """A JSON limit failure must not publish any part of the requested answer."""
    assert result.returncode == 2, result.stderr
    refusal = json.loads(result.stdout)
    assert set(refusal) == {"status", "error"}
    assert refusal["status"] == "budget_exhausted"
    assert message in refusal["error"]["message"]


def run_installed_console(
    interpreter: str, cwd: Path, *args: str, expected: int = 0, timeout: int = 30
) -> subprocess.CompletedProcess[str]:
    result = subprocess.run(
        console_command(interpreter, *args),
        cwd=cwd,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    assert result.returncode == expected, result
    return result
