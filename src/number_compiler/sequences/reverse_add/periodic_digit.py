"""Two reverse-add ticks on a source with one repeated radix digit."""

from fractions import Fraction

from number_compiler.arithmetic.fields.backward_radix import (
    backward_radix_work_bound,
    checked_backward_band,
)


def checked_two_tick_digit_band(
    source: Fraction, radix: int, count: int, max_bits: int
) -> tuple[int, ...] | None:
    """Project a proper period-one source when its first sum stays proper.

    If q divides b−1, a/q repeats the digit d=a(b−1)/q.  For
    2d < b−1 its first endpoint also has period one, so two ticks give
    4d/(b−1).  The extra state bit covers that unreduced numerator and
    thus both original endpoint checks and their one-digit period folds.
    """
    numerator, denominator = source.numerator, source.denominator
    if (radix - 1) % denominator or max_bits < radix.bit_length() + 1:
        return None
    digit = numerator * ((radix - 1) // denominator)
    if 2 * digit >= radix - 1:
        return None
    band = checked_backward_band(
        source,
        radix,
        0,
        1,
        max_work=backward_radix_work_bound(1, 0, denominator),
    )
    if band is None:
        return None
    if (
        band.source != source
        or band.radix != radix
        or band.start != 0
        or band.digits != (digit,)
        or band.initial_remainder != numerator
        or band.final_remainder != numerator
    ):
        raise ValueError("reverse-add single-digit source seam differs")
    return ((4 * digit) % (radix - 1),) * count
