"""Cross-radix native π floor and fail-closed enclosure controls."""

from fractions import Fraction
from pathlib import Path

import pytest

from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.arithmetic.fields.certified_real import certified_scaled_floor
from tests.support.native_cpp import run_cpp_control

pytestmark = pytest.mark.validation


def test_native_pi_floor_matches_exact_source_and_charge(tmp_path: Path) -> None:
    root = Path(__file__).resolve().parents[3]
    output = run_cpp_control(
        Path(__file__).with_name("native_certified_pi.cpp"),
        tmp_path / "native_certified_pi",
        includes=(root / "src/number_compiler/kernels/native_common",),
    )
    rows = output.splitlines()
    assert len(rows) == 36

    def arctan(denominator: int, terms: int) -> Fraction:
        return sum(
            (
                Fraction((-1) ** k, (2 * k + 1) * denominator ** (2 * k + 1))
                for k in range(terms)
            ),
            Fraction(),
        )

    lower = 16 * arctan(5, 80) - 4 * arctan(239, 81)
    upper = 16 * arctan(5, 81) - 4 * arctan(239, 80)
    for row in rows[:32]:
        offset, radix, digits, accepted, limbs, cost, divisions, chunks = row.split()
        source = PiOffset(int(offset))
        charged: list[int] = []
        expected = certified_scaled_floor(
            source, int(digits), 4096, charged.append, radix=int(radix)
        )
        scale = int(radix) ** int(digits)
        low = (lower + int(offset)) * scale
        high = (upper + int(offset)) * scale
        independent = low.numerator // low.denominator
        assert high.numerator // high.denominator == independent == expected
        assert accepted == "1"
        assert int(limbs, 16) == independent
        assert int(cost) == sum(charged)
        assert int(divisions) > 0 and int(chunks) == 6 * int(divisions)
    ambiguity, overflow, offset_bound, digit_bound = (row.split() for row in rows[32:])
    assert ambiguity[:4] == ["0", "2", "6", "0"]
    # Independent directed first-pass Machin bounds straddle integer 201;
    # the Python owner refines the enclosure and obtains that exact floor.
    assert 51436 // 256 == 200 and 51508 // 256 == 201
    assert certified_scaled_floor(PiOffset(), 6, 4096, lambda _: None, radix=2) == 201
    assert overflow[:4] == ["0", "36", "32", "0"]
    assert offset_bound[:4] == ["4096", "8", "0", "0"]
    assert digit_bound[:4] == ["0", "8", "33", "0"]
    for declined in (ambiguity, overflow, offset_bound, digit_bound):
        assert int(declined[4], 16) == 0x1234
