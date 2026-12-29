"""Bounded source-issued windows of one periodic reverse-add step."""

import os
from collections.abc import Iterable, Iterator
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


def bounded_period(radix: int, denominator: int, lookahead: int) -> int:
    """Use only explicitly checked returns, without searching for an order."""
    bound = denominator - 1
    if pow(radix, lookahead, denominator) == 1:
        bound = min(bound, lookahead)
    if pow(radix, 2, denominator) == 1:
        bound = min(bound, 2)
    return bound


def checked_source_sums(
    source: Fraction, radix: int, first: int, count: int
) -> Iterator[int] | None:
    """Issue ordered forward-plus-reverse columns from one checked band."""
    band = checked_backward_band(
        source,
        radix,
        first - 1,
        count,
        max_work=backward_radix_work_bound(count, first - 1, source.denominator),
    )
    if band is None:
        return None

    def columns() -> Iterator[int]:
        remainder = (
            source.numerator
            * pow(radix, first - 1, source.denominator)
            % source.denominator
        )
        for digit in band.digits:
            forward, remainder = divmod(radix * remainder, source.denominator)
            yield forward + digit

    return columns()


def resolve_periodic_columns(
    source: Iterable[int], radix: int, count: int, lookahead: int, period_bound: int
) -> tuple[int, ...] | WindowDecline:
    """Resolve the selected columns from their first nonneutral successor."""
    columns: list[int] = []
    carry: int | None = None
    for index, column in enumerate(source):
        if index < count:
            columns.append(column)
        elif column != radix - 1:
            carry = int(column >= radix)
            break
    if carry is None:
        if lookahead < period_bound:
            return WindowDecline.UNRESOLVED
        carry = 1
    output: list[int] = []
    for column in reversed(columns):
        carry, digit = divmod(column + carry, radix)
        output.append(digit)
    return tuple(reversed(output))


def periodic_reverse_add_window(
    source: Fraction, radix: int, start: int, count: int, max_bits: int
) -> tuple[int, ...] | WindowDecline | None:
    """Try a fractional window when the complete endpoint is budget-safe.

    A reduced coprime denominator has first-return period at most q - 1.
    A checked modular return at the funded lookahead can shorten that bound.
    The bound covers the original period fold, radix powers, and both
    components of the unreduced sum; unresolved carry declines.
    """
    if os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX") != "1":
        return None
    if type(source) is not Fraction or not 0 < source < 1:
        return None
    if type(max_bits) is not int or max_bits < 1 or start < 1:
        return None
    denominator = source.denominator
    if radix > 36 or denominator > 2**31 - 1 or gcd(radix, denominator) != 1:
        return None
    lookahead = min(count, denominator - 1)
    period_bound = bounded_period(radix, denominator, lookahead)
    # A checked radix return bounds the neutral-carry search independently of
    # the requested output width. Never acquire more lookahead than that bound.
    lookahead = min(lookahead, period_bound)
    if denominator.bit_length() + period_bound * radix.bit_length() + 2 > max_bits:
        return None
    total = count + lookahead
    if total > 4096 or start - 1 > 2**63 - 1:
        return None
    columns = checked_source_sums(source, radix, start, total)
    if columns is None:
        return None
    return resolve_periodic_columns(columns, radix, count, lookahead, period_bound)
