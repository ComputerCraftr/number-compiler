"""Exercise source and work-accounting boundary in both installed wheels."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    find_installed_interpreter,
    fixture_command,
)

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_source_and_checker_share_work_budget(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    fixture = Path(__file__).with_name("installed_xor_source_ledger.py")
    process = subprocess.run(
        fixture_command(python, fixture),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    assert json.loads(process.stdout) == {"source_and_shared_budget": True}
