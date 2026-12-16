"""Check packed Q19 action and admitted owner in the native wheel."""

import subprocess
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


@pytest.mark.validation
def test_installed_q19_birth64(tmp_path: Path) -> None:
    subprocess.run(
        fixture_command(
            installed_interpreter("native"),
            Path(__file__).with_name("q19_birth64_installed_fixture.py"),
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
