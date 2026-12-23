"""Check disjoint decimal-edge transitions in the installed native wheel."""

import os
import subprocess
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment


@pytest.mark.validation
def test_installed_decimal_edges() -> None:
    installed = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if not installed:
        pytest.skip("requires a native wheel")
    subprocess.run(
        [
            installed,
            "-B",
            "-I",
            str(Path(__file__).with_name("decimal_edges_fixture.py")),
        ],
        check=True,
        env=installed_environment(),
    )
