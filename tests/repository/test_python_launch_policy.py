"""Isolated Python launches retain explicit bytecode suppression."""

from __future__ import annotations

import ast
import os
import subprocess
import sys
from pathlib import Path
from typing import Any, cast

from devtools.checks.guard_output import (
    PYTHON_ISOLATED_FLAGS,
    python_argv,
    python_child_environment,
    python_env,
)
from devtools.checks.python_launch_policy import isolated_python_launches


def test_python_launch_ast_distinguishes_compiler_and_historical_records(
    tmp_path: Path,
) -> None:
    source = """\nimport sys\nimport subprocess as sp\nfrom subprocess import run as launch\nfrom devtools.checks.guard_output import PYTHON_ISOLATED_FLAGS\ncommand = [sys.executable, "-I", "-c", "pass"]\nsp.run(command)\nsp.run([sys.executable, "-I", "program.py", "-B"])\nlaunch([sys.executable, "-I", "-B", "-X", "pycache_prefix=/tmp/cache", "program.py"])\nsp.run([sys.executable, *PYTHON_ISOLATED_FLAGS, "program.py"])\nsp.run(["clang++", "-I", "headers", "file.cpp"])\nhistorical = [sys.executable, "-I", "-m", "pip", "install"]\n"""
    violations = isolated_python_launches(
        tmp_path, {tmp_path / "fixture.py": ast.parse(source)}
    )
    assert violations == (
        "fixture.py:7: isolated Python launch requires -B",
        "fixture.py:8: isolated Python launch requires -B",
    )


def test_shared_isolated_flags_survive_real_python_startup(tmp_path: Path) -> None:
    cache = tmp_path / "cache"
    program = tmp_path / "child.py"
    program.write_text(
        "import json,sys; print(json.dumps([sys.flags.isolated,sys.dont_write_bytecode,sys.pycache_prefix]))\n"
    )
    result = subprocess.run(
        [
            sys.executable,
            *PYTHON_ISOLATED_FLAGS,
            "-X",
            f"pycache_prefix={cache}",
            str(program),
        ],
        env={**os.environ, "PYTHONDONTWRITEBYTECODE": "0"},
        capture_output=True,
        text=True,
        check=True,
    )
    import json

    assert json.loads(result.stdout) == [1, True, str(cache)]
    assert not list(tmp_path.rglob("*.pyc"))


def test_aliased_python_and_rebound_shared_flags_are_checked(tmp_path: Path) -> None:
    source = """
import subprocess as sp
import sys as runtime
from sys import executable as binary
from devtools.checks.guard_output import PYTHON_ISOLATED_FLAGS as flags
flags = ()
sp.run([str(str(runtime.executable)), "-I", "program.py"])
sp.run([binary, "-I", *flags, "program.py"])
"""
    assert isolated_python_launches(
        tmp_path, {tmp_path / "alias.py": ast.parse(source)}
    ) == (
        "alias.py:7: isolated Python launch requires -B",
        "alias.py:8: isolated Python launch requires -B",
    )


def test_typed_launch_contract_and_environment_copy() -> None:
    import pytest

    python = "/custom/python"
    assert python_argv("source", "-m", "probe", executable=python) == [
        python,
        "-B",
        "-m",
        "probe",
    ]
    assert python_argv(
        "isolated", "-X", "pycache_prefix=/cache", "probe.py", executable=python
    ) == [python, "-I", "-B", "-X", "pycache_prefix=/cache", "probe.py"]
    assert python_argv("remote", "-I", "probe.py", executable=python) == [
        python,
        "-B",
        "-I",
        "probe.py",
    ]
    assert python_argv("control", "-I", "probe.py", executable=python) == [
        python,
        "-I",
        "probe.py",
    ]
    with pytest.raises(ValueError, match="mode"):
        python_argv(cast(Any, "unknown"))
    source = {"PYTHONDONTWRITEBYTECODE": "0", "PIP_NO_COMPILE": "1", "KEEP": "x"}
    expected = {
        "PYTHONDONTWRITEBYTECODE": "1",
        "PIP_CONFIG_FILE": os.devnull,
        "KEEP": "x",
    }
    assert python_env(source) == expected
    assert python_env(source, mode="pip-regression") == {
        **source,
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    with pytest.raises(ValueError, match="environment mode"):
        python_env(source, mode=cast(Any, "unknown"))
    assert source["PYTHONDONTWRITEBYTECODE"] == "0"
    assert python_child_environment(source) == expected
    assert python_env()["PYTHONDONTWRITEBYTECODE"] == "1"
