"""Shared native affine prefixes match independent exact square bounds."""

from pathlib import Path

import pytest

from number_compiler.arithmetic.fields.certified_real import (
    certified_scaled_floor,
    golden_ratio,
)
from tests.support.native_cpp import run_cpp_control

pytestmark = pytest.mark.validation


def test_affine_root_native_prefix_and_charges(tmp_path: Path) -> None:
    root = Path(__file__).resolve().parents[3]
    output = run_cpp_control(
        Path(__file__).with_name("native_certified_affine.cpp"),
        tmp_path / "native_certified_affine",
        includes=(root / "src/number_compiler/kernels/native_common",),
    )
    rows = output.splitlines()
    assert len(rows) == 12
    for row in rows:
        radix_text, width_text, cost_text, digits = row.split()
        radix, width = int(radix_text), int(width_text)
        scale = radix**width
        value = int(digits, radix)
        assert (2 * value - scale) ** 2 < 5 * scale**2
        assert 5 * scale**2 < (2 * (value + 1) - scale) ** 2
        charges: list[int] = []
        assert (
            certified_scaled_floor(
                golden_ratio(), width, 4096, charges.append, radix=radix
            )
            == value
        )
        assert sum(charges) == int(cost_text)
