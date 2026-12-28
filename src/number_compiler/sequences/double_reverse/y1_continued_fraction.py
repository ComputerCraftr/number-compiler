"""Bounded ordinary CF readout of the padded two-step 2√2 source.

The exact source enclosure is `y1_cf_source_prefix_bracket`; the guarded
reciprocal follows `y1_cf_guarded_interval_step`. This is a finite readout.
"""

from __future__ import annotations

from fractions import Fraction
from math import isqrt

from number_compiler.arithmetic.fields.certified_cf_interval import (
    CFReadoutBudget,
    GuardedCFInterval,
    read_source_interval,
)


class _Y1CFBracketSource:
    """The padded two-step 2√2 source and its decimal prefix enclosure."""

    def bracket(self, source_digits: int) -> tuple[Fraction, Fraction]:
        scale = 10**source_digits
        source = isqrt(8 * scale * scale)
        digits = source % scale
        mask = 0
        place = 1
        for _ in range(source_digits):
            digits, digit = divmod(digits, 10)
            mask += (digit >= 5) * place
            place *= 10
        lower = 20 * source - 99 * mask
        denominator = 5 * scale
        return Fraction(lower, denominator), Fraction(lower + 9, denominator)


def y1_continued_fraction(
    source_digits: int, coefficients: int, *, budget: CFReadoutBudget
) -> GuardedCFInterval:
    """Read a certified finite prefix or return the guarded partial prefix."""
    return read_source_interval(
        _Y1CFBracketSource(), source_digits, coefficients, budget=budget
    )
