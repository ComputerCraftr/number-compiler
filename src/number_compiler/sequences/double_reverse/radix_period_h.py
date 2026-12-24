"""Checked local open action on a source-issued rational period and seam."""

from fractions import Fraction

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.sequences.double_reverse.open_h_pair import (
    OpenHAction,
    try_open_h_pair,
)


def checked_open_period_response(
    window: bytearray,
    prefix: int,
    period: int,
    scale: int,
    cycle: int,
    checked: Fraction,
    response: OrderedRadixResponse,
    action: OpenHAction,
    max_bits: int,
) -> Fraction | None:
    """Check one canonical prefix/period without repeating the source word.

    `window` is [units, prefix digits, one period], and the checked rational
    pair remains authority. The source owner retains all marker and cap duties.
    """
    radix = response.radix
    if len(window) != 1 + prefix + period or period < 1 or len(window) > 513:
        return None
    # A larger intermediate scale is not needed by the checked owner. Decline
    # before allocating it so this optional route adds no cap refusal.
    if scale.bit_length() + radix.bit_length() - 1 > max_bits:
        return None
    output_scale = scale * radix
    if output_scale.bit_length() > max_bits:
        return None
    period_first = window[1 + prefix]
    period_second = window[2 + prefix] if period > 1 else period_first
    period_last = window[-1]
    window.append(period_first)
    digits = try_open_h_pair(window, radix, response.multiplier, action=action)
    if digits is None:
        return None
    try:
        before = 0
        following = 0
        for index, digit in enumerate(digits):
            if index <= prefix:
                before = before * radix + digit
            else:
                following = following * radix + digit
        wrap = response.open_window(
            bytearray((period_last, period_first, period_second))
        )[0]
        following = following * radix + wrap
        fractional = Fraction(before * cycle + following, output_scale)
        if fractional >= 1:
            # A repeating-(radix-1) representation needs its own endpoint rule.
            return None
        candidate = checked.numerator // checked.denominator + fractional
        if candidate != checked:
            raise ValueError(
                "open H period response differs from checked rational pair"
            )
        return candidate
    finally:
        digits.clear()
