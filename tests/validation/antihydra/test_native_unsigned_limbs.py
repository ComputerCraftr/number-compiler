"""Independent integer controls for the native fixed-width limb arithmetic."""

from __future__ import annotations

from pathlib import Path

import pytest

from tests.support.native_cpp import run_cpp_control

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("portable", (False, True))
def test_native_limb_arithmetic_matches_python_integers(
    tmp_path: Path, portable: bool
) -> None:
    root = Path(__file__).resolve().parents[3]
    output = run_cpp_control(
        Path(__file__).with_name("native_unsigned_limbs.cpp"),
        tmp_path / "unsigned_limbs",
        includes=(root / "src/number_compiler/kernels/native_common",),
        defines=("NUMBER_COMPILER_TEST_PORTABLE_LIMBS",) if portable else (),
    )
    rows = output.splitlines()
    assert len(rows) == 1029
    mask = (1 << 64) - 1
    saw_double_carry = False
    for row in rows:
        (
            left,
            right,
            inlet,
            product_inlet,
            product,
            high,
            summed,
            carry,
            difference,
            borrow,
        ) = map(int, row.split())
        exact_product = left * right + product_inlet
        exact_sum = left + right + inlet
        exact_difference = left - right - inlet
        assert (product, high) == (exact_product & mask, exact_product >> 64)
        assert (summed, carry) == (exact_sum & mask, exact_sum >> 64)
        assert (difference, borrow) == (exact_difference & mask, exact_difference < 0)
        saw_double_carry |= left == right == inlet == mask and carry == 2
    assert saw_double_carry
