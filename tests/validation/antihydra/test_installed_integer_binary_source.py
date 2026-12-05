"""Exercise the source-issued binary opening through installed wheels."""

import json
from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import run_installed_wheel_fixture
from tests.support.oeis import oeis_rows

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_integer_binary_source(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("integer_binary_source_installed_fixture.py"),
        mode,
        input_text=json.dumps(oeis_rows("A386792")[:11]),
    )
