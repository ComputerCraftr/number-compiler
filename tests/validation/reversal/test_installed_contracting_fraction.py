"""Installed rational return supports far fractional reads without an endpoint."""

import json
from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import (
    installed_interpreter,
    run_installed_console,
    run_installed_wheel_fixture,
)
from tests.validation.reversal.installed_contracting_fraction_fixture import (
    START,
    arguments,
    independent_digits,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_contracting_fraction(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("installed_contracting_fraction_fixture.py")
    run_installed_wheel_fixture(fixture, mode)
    result = run_installed_console(installed_interpreter(mode), tmp_path, *arguments())
    packet = json.loads(result.stdout)
    band = packet["info"]["spatial.digit-band"]
    assert packet["value"] is None
    assert band["start"] == START and band["digits"] == list(independent_digits())
