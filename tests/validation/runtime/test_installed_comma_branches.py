"""Published branch-table comparisons through fresh installed entry points."""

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
from tests.support.oeis import oeis_rows


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_comma_branches_match_published_reference(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    rows = oeis_rows("A400003")
    assert len(rows) == 314
    fixture = Path(__file__).with_name("comma_branches_installed_fixture.py")
    completed = subprocess.run(
        fixture_command(interpreter, fixture),
        input=json.dumps(rows),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=55,
    )
    assert json.loads(completed.stdout) == {"rows": 314, "first": 0, "last": 1}
    for entry_point in (console_command, module_command):
        for command in ("comma-branches", "A400003"):
            result = subprocess.run(
                entry_point(interpreter, command, "--nth", "3", "--info", "metrics"),
                cwd=tmp_path,
                env=installed_environment(),
                capture_output=True,
                text=True,
                check=True,
                timeout=15,
            )
            assert result.stdout.strip() == "1"
            assert json.loads(result.stderr)["metrics"]["schema_version"] == 9
        result = subprocess.run(
            entry_point(interpreter, "comma", "--nth", "1", "--format", "json"),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            check=True,
            timeout=15,
        )
        assert json.loads(result.stdout)["value"] == "20"
