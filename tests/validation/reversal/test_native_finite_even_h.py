"""Compile the real bounded finite H action against independent digit passes."""

from pathlib import Path

import pytest

from tests.support.native_cpp import run_cpp_control


@pytest.mark.validation
def test_finite_even_h_against_physical_digit_passes(tmp_path: Path) -> None:
    root = Path("src/number_compiler/kernels/native_reverse")
    run_cpp_control(
        Path("tests/validation/reversal/native_finite_even_h.cpp"),
        tmp_path / "native-finite-even-h",
        includes=(root,),
        linked_sources=(root / "reflected_multiply_engine.cpp",),
    )
