"""Checked local open action on a source-issued rational period and seam."""

from fractions import Fraction

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.sequences.double_reverse.open_h_pair import (
    OpenHAction,
    try_open_h_pair,
)


def checked_open_period_ratio(
    window: bytearray,
    prefix: int,
    period: int,
    scale: int,
    cycle: int,
    checked_numerator: int,
    checked_denominator: int,
    response: OrderedRadixResponse,
    action: OpenHAction,
    max_bits: int,
    *,
    reference: Fraction | None = None,
) -> bool | None:
    """Check native digits against an already validated rational field ratio."""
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
        numerator = before * cycle + following
        if reference is not None or output_scale <= 0 or cycle <= 0:
            # Keep the original normalized-Fraction check on legacy fallback.
            fractional = Fraction(numerator, output_scale)
            if fractional >= 1:
                return None
            checked = (
                reference
                if reference is not None
                else Fraction(checked_numerator, checked_denominator)
            )
            candidate = checked.numerator // checked.denominator + fractional
            if candidate != checked:
                raise ValueError(
                    "open H period response differs from checked rational pair"
                )
            return True
        if numerator >= output_scale:
            # A repeating-(radix-1) representation needs its own endpoint rule.
            return None
        if (
            numerator * checked_denominator
            != (checked_numerator % checked_denominator) * output_scale
        ):
            raise ValueError(
                "open H period response differs from checked rational pair"
            )
        return True
    finally:
        digits.clear()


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
    """Retain the checked Fraction as authority for existing callers."""
    verified = checked_open_period_ratio(
        window,
        prefix,
        period,
        scale,
        cycle,
        checked.numerator,
        checked.denominator,
        response,
        action,
        max_bits,
        reference=checked,
    )
    return checked if verified else None
