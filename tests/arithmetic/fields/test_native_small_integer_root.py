"""The bounded native root agrees with an independent exact integer oracle."""

from math import isqrt
from pathlib import Path

import pytest

from tests.support.native_cpp import run_cpp_control

pytestmark = pytest.mark.validation


def test_native_root_exhausts_unsigned_byte_domain(tmp_path: Path) -> None:
    root = Path(__file__).resolve().parents[3]
    output = run_cpp_control(
        Path(__file__).with_name("native_small_integer_root.cpp"),
        tmp_path / "native_small_integer_root",
        includes=(root / "src/number_compiler/kernels/native_common",),
    )
    rows = [tuple(map(int, line.split())) for line in output.splitlines()]
    assert rows == [(value, isqrt(value), 4) for value in range(256)]
