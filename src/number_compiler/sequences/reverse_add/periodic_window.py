"""Bounded source-issued windows of one periodic reverse-add step."""

import os
from enum import Enum
from fractions import Fraction
from math import gcd

from number_compiler.arithmetic.fields.backward_radix import (
    backward_radix_work_bound,
    checked_backward_band,
)


class WindowDecline(Enum):
    """A checked proposal could not determine the requested carry."""

    UNRESOLVED = 1


def periodic_reverse_add_window(
    source: Fraction, radix: int, start: int, count: int, max_bits: int
) -> tuple[int, ...] | WindowDecline | None:
    """Try a fractional window when the complete endpoint is budget-safe.

    A reduced coprime denominator has first-return period at most q - 1.
    The conservative bound below covers the original period fold, radix
    powers, and both components of the unreduced sum. The suffix lookahead
    is bounded by the requested width; an unresolved carry declines.
    """
    if os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX") != "1":
        return None
    if type(source) is not Fraction or not 0 < source < 1:
        return None
    if type(max_bits) is not int or max_bits < 1 or start < 1:
        return None
    numerator, denominator = source.numerator, source.denominator
    if (
        radix > 36
        or denominator > 2**31 - 1
        or gcd(radix, denominator) != 1
        or denominator.bit_length() + (denominator - 1) * radix.bit_length() + 2
        > max_bits
    ):
        return None
    lookahead = min(count, denominator - 1)
    total = count + lookahead
    if total > 4096 or start - 1 > 2**63 - 1:
        return None
    band = checked_backward_band(
        source,
        radix,
        start - 1,
        total,
        max_work=backward_radix_work_bound(total, start - 1, denominator),
    )
    if band is None:
        return None
    remainder = numerator * pow(radix, start - 1, denominator) % denominator
    columns: list[int] = []
    carry: int | None = None
    for index, digit in enumerate(band.digits):
        forward, remainder = divmod(radix * remainder, denominator)
        column = forward + digit
        if index < count:
            columns.append(column)
        elif column != radix - 1:
            carry = int(column >= radix)
            break
    if carry is None:
        if lookahead != denominator - 1:
            return WindowDecline.UNRESOLVED
        # The full phase orbit is neutral: the exact sum has the canonical
        # carry from the infinite radix-minus-one suffix.
        carry = 1
    output: list[int] = []
    for column in reversed(columns):
        carry, digit = divmod(column + carry, radix)
        output.append(digit)
    return tuple(reversed(output))
