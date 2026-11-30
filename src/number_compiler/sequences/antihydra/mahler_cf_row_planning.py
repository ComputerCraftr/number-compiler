"""Exact row widths and memory estimates for ordered power-of-five actions."""

from __future__ import annotations

from collections.abc import Iterator
from sys import getsizeof, int_info

from number_compiler.arithmetic.fields.radix import radix_width


def _row_prefix_words(rows: int, coefficients: int) -> int:
    digits = (4 * coefficients + int_info.bits_per_digit - 1) // int_info.bits_per_digit
    matrix_bytes = getsizeof((0, 0, 0, 0)) + 4 * (
        getsizeof(0) + digits * int_info.sizeof_digit
    )
    # Include both prefix tuples during construction, including their references.
    prefix_bytes = 2 * (getsizeof(()) + rows * (getsizeof((0,)) - getsizeof(())))
    return (prefix_bytes + rows * matrix_bytes + 7) // 8


def _reciprocal_window(
    quotient: int, width: int, threshold: int, start: int, rows: int, cap: int
) -> tuple[tuple[int, ...], int, int]:
    """Choose significant widths and the exact final cut from the first inlet."""
    place = threshold // 10
    if not place <= quotient < threshold:
        raise ArithmeticError("power-of-five width admission failed")
    if rows == 1 or cap <= width - start:
        count = min(width - start, cap)
        end = start + count
        return (width,), count, 0 if end == width else end

    # For t=1,2,3 the extra decade starts at input 2,4,8 times
    # the leading place respectively. At t=4 it starts at 8/5.
    widths = [width, width + (quotient >= 2 * place)]
    if rows >= 3:
        widths.append(width + 1 + (quotient >= 4 * place))
    if rows >= 4:
        widths.append(width + 2 + (quotient >= 8 * place))
    if rows == 5:
        widths.append(width + 2 + (5 * quotient >= 8 * place))
    total = sum(widths) - start
    if cap >= total:
        return tuple(widths), total, 0
    cut = cap + start
    for index, selected in enumerate(widths):
        if cut <= selected:
            return tuple(widths[: index + 1]), cap, 0 if cut == selected else cut
        cut -= selected
    raise ArithmeticError("reciprocal cut outside admitted widths")


def _geometric_rows(
    value: int, rows: int, lane_width: int
) -> Iterator[tuple[int, int]]:
    base = 10**lane_width
    factor = 5 * base
    packed = 5 * value * ((factor**rows - 1) // (factor - 1))
    for _ in range(rows):
        packed, lane = divmod(packed, base)
        yield lane, radix_width(lane, 10)
    if packed:
        raise ArithmeticError("geometric ×5 lanes did not close")


def _pack_settled_decimal(value: int) -> int:
    """Encode a source-qualified settled value into decimal lanes."""
    packed = 0
    shift = 0
    while value:
        value, digit = divmod(value, 10)
        packed |= digit << shift
        shift += 24
    return packed
