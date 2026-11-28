"""Ordered cuts of the already-issued packed ×5 spatial rows."""

from typing import TypeAlias

from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    MatrixEntries,
    append_decimal_digits,
    multiply_entries,
)

from .mahler_cf_low_period import settled_interval

PackedPow5Row: TypeAlias = tuple[int, int, int, int, int]


def packed_pow5_segment(
    rows: tuple[PackedPow5Row, ...], start: int, count: int
) -> Matrix2:
    """Fold the changing columns and use the exact six-column suffix action."""
    entries: MatrixEntries = (1, 0, 0, 1)
    if not count:
        return Matrix2(entries)
    for value, width, first, extent, exponent in rows:
        if start >= extent:
            start -= extent
            continue
        size = min(count, extent - start)
        trailing = width - first - start - size
        tail = min(size, max(0, 6 - trailing))
        head = size - tail
        if head:
            upper = value >> (24 * (trailing + tail))
            if first + start:
                upper &= (1 << (24 * head)) - 1
            digits = upper.to_bytes(3 * head, "big")[2::3]
            entries = append_decimal_digits(digits, entries)
        if tail:
            entries = multiply_entries(
                entries, settled_interval(exponent, tail, trailing)
            )
        count -= size
        if not count:
            return Matrix2(entries)
        start = 0
    raise ArithmeticError("packed CF interval exceeds its issued rows")
