"""Installed edge-only reverse/add requests share only source-issued receipts."""

from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_q19_edge_checkpoint_installed_cli(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("q19_edge_checkpoint_fixture.py"), mode
    )
