"""Independent finite-digit controls for phase-indexed physical cuts."""

from fractions import Fraction

import pytest

from number_compiler.arithmetic.fields.backward_radix import (
    paired_rational_physical_cut,
)
from tests.support.radix_physical_cut import literal_physical_cut


def _whole_width(value: Fraction, base: int) -> int:
    whole = value.numerator // value.denominator
    width = 0
    while whole:
        whole //= base
        width += 1
    return width


@pytest.mark.parametrize(
    ("source", "base", "limits", "correction", "approach"),
    [
        (Fraction(4, 3), 10, (Fraction(10),), Fraction(-7), "below"),
        (Fraction(4, 3), 5, (Fraction(10), Fraction(5)), Fraction(-7), "below"),
        (Fraction(28, 3), 10, (Fraction(10),), Fraction(17), "above"),
        (Fraction(28, 3), 5, (Fraction(50), Fraction(25)), Fraction(13), "above"),
    ],
)
def test_physical_first_cut_matches_exact_fixed_width_reversal(
    source: Fraction,
    base: int,
    limits: tuple[Fraction, ...],
    correction: Fraction,
    approach: str,
) -> None:
    for cut in range(1, 9):
        result = paired_rational_physical_cut(
            source,
            base,
            3,
            cut,
            max_period=8,
            max_state_bits=4096,
            max_work=10**12,
        )
        expected = literal_physical_cut(source, base, 3, cut)
        assert result.first_value == expected
        assert result.first_width == _whole_width(expected, base)
        assert result.phase == cut % len(limits)
        assert result.phase_limit == limits[result.phase]
        assert result.correction == correction
        assert result.approach == approach
        assert expected == result.phase_limit + correction / base**cut
