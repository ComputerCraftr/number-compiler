"""Check physical decimal faces through both installed command entry points."""

import json
import subprocess
from math import comb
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
def test_installed_pow5_faces(mode: Literal["native", "pure"], tmp_path: Path) -> None:
    interpreter = installed_interpreter(mode)
    name = "arithmetic.continued-fraction"
    args = (
        "antihydra",
        "--nth",
        "0",
        "--no-value",
        "--format",
        "json",
        "--info",
        name,
        "--modulus",
        "65537",
        "--continued-fraction-face-sums",
    )
    refused = subprocess.run(
        module_command(interpreter, *args, "1000,12,5,12", "--max-observer-terms", "1"),
        cwd=tmp_path,
        env=installed_environment(),
        text=True,
        capture_output=True,
        check=False,
        timeout=15,
    )
    assert refused.returncode == 2 and "budget" in refused.stderr and not refused.stdout
    for entry, coordinates, expected in (
        (console_command, "1000,12,5,25", []),
        (
            module_command,
            "1000,48,16,12",
            [26215, 42715, 22616, 47397, 41421, 58257, 27227],
        ),
        (
            console_command,
            "1000,52,18,12",
            [39322, 49912, 10608, 3286, 19820, 60664, 53880],
        ),
    ):
        result = subprocess.run(
            entry(interpreter, *args, coordinates),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        if mode == "pure" and expected:
            assert result.returncode == 2 and "budget" in result.stderr
            continue
        assert result.returncode == 0, result.stderr
        packet = json.loads(result.stdout)["info"][name]
        assert 0 < packet["work_units"] <= 1_000_000
        assert 0 < packet["workspace_bytes"] <= 8_388_608
        if expected:
            assert packet["method"] == "native-inverted"
            assert packet["face"] == 12
            assert packet["moments"] == [expected]
        else:
            assert packet["method"].startswith(mode if mode == "native" else "portable")
            rows = [[0] * 7 for _ in range(25)]
            for t in range(128):
                pair = pow(5, 1000 + 8 * t, 10**12) // 10**10
                row = rows[5 * (pair // 20) + (pair % 10) // 2]
                for j in range(7):
                    row[j] = (row[j] + comb(t, j)) % 65537
            assert packet["moments"] == rows


@pytest.mark.validation
def test_installed_native_pow5_split_guards(tmp_path: Path) -> None:
    from tests.support.installed_wheel_fixture import fixture_command

    fixture = Path(__file__).with_name("pow5_faces_installed_fixture.py")
    subprocess.run(
        fixture_command(installed_interpreter("native"), fixture),
        cwd=tmp_path,
        env=installed_environment(),
        check=True,
        timeout=15,
    )
