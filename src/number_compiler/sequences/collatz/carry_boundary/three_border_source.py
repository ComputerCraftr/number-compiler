"""Shared arithmetic for an already selected decimal three-border source."""

from number_compiler.arithmetic.fields.two_adic import v2_positive


def is_three_border_source(source: object) -> bool:
    """Recognize exactly positive integer sources ending in decimal three."""
    return type(source) is int and source > 0 and source % 10 == 3


def three_border_upper_numerator(source: int) -> int:
    """Return (3*source+1)/10; caller has checked its source guard."""
    return 3 * ((source - 3) // 10) + 1


def zero_tail_return_capacity(source: int) -> int:
    """Exact zero-tail return capacity; caller has checked its source guard."""
    return (v2_positive(source + 1) - 1) // 2
