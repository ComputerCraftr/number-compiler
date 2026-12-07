"""Independent integer controls for the native fixed-width limb arithmetic."""

from __future__ import annotations

from pathlib import Path

import pytest

from tests.support.native_cpp import run_cpp_control

pytestmark = pytest.mark.validation


def test_native_limb_arithmetic_matches_python_integers(tmp_path: Path) -> None:
    root = Path(__file__).resolve().parents[3]
    output = run_cpp_control(
        Path(__file__).with_name("native_unsigned_limbs.cpp"),
        tmp_path / "unsigned_limbs",
        includes=(root / "src/number_compiler/kernels/native_common",),
    )
    rows = output.splitlines()
    if not rows:
        pytest.skip("native fixed-width limbs require 128-bit integer support")
    assert len(rows) == 98
    mask = (1 << 64) - 1
    for row in rows:
        left, right, inlet, product, high, summed, carry, difference, borrow = map(
            int, row.split()
        )
        exact_product = left * right + inlet
        exact_sum = left + right + inlet
        exact_difference = left - right - inlet
        assert (product, high) == (exact_product & mask, exact_product >> 64)
        assert (summed, carry) == (exact_sum & mask, exact_sum >> 64)
        assert (difference, borrow) == (exact_difference & mask, exact_difference < 0)
