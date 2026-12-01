"""Arithmetic laws for an already authenticated Mahler odd return."""

from __future__ import annotations

from number_compiler.arithmetic.fields.consumer_pullback import (
    ExactRational,
    HalfOpenInterval,
)
from number_compiler.arithmetic.fields.two_adic import v2_positive
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)
from number_compiler.sequences.antihydra.mahler_source_actions import (
    MAX_MAHLER_SOURCE_EXTENT,
)


def odd_return_chart(
    exponent: int,
) -> HalfOpenInterval:
    """Pull back the next odd fractional cell through one odd return.

    This is a chart calculation.  A caller still needs an authenticated
    integer source and the complete intermediate action guard.
    """
    if type(exponent) is not int or not 1 <= exponent <= MAX_MAHLER_SOURCE_EXTENT:
        raise ValueError("odd return extent exceeds the source bound")
    two = 1 << exponent
    three = 3**exponent
    return HalfOpenInterval(
        ExactRational(three + two, 3 * three),
        ExactRational(2 * three + 3 * two, 6 * three),
    )


def odd_return_clock(fraction: ExactRational, *, max_extent: int) -> int | None:
    """Select the unique next odd chart without traversing the elapsed ticks."""
    if type(fraction) is not ExactRational:
        raise TypeError("odd return clock requires an exact fraction")
    fraction.validate()
    if type(max_extent) is not int or not 1 <= max_extent <= MAX_MAHLER_SOURCE_EXTENT:
        raise ValueError("odd return clock exceeds the source bound")
    if not ExactRational(1, 3) < fraction < ExactRational(1, 2):
        return None
    lower, upper = 1, max_extent
    while lower <= upper:
        candidate = (lower + upper) // 2
        chart = odd_return_chart(candidate)
        if fraction < chart.lower:
            lower = candidate + 1
        elif fraction >= chart.upper:
            upper = candidate - 1
        else:
            return candidate
    return None


def odd_return_admits(
    action: MahlerJointFutureAction,
    source: int,
    fraction: ExactRational,
    *,
    next_odd: bool,
) -> bool:
    """Check a source-issued odd return and its complete fractional guard."""
    if type(action) is not MahlerJointFutureAction:
        raise TypeError("odd return requires an exact joint action")
    if type(fraction) is not ExactRational or type(next_odd) is not bool:
        raise TypeError("odd return needs an exact fraction and next-branch flag")
    fraction.validate()
    action.__post_init__()
    q = action.extent
    if (
        type(source) is not int
        or source <= 0
        or source & 1 == 0
        or q < 1
        or action.gain != 3**q
        or action.innovation != 3 ** (q - 1)
        or v2_positive(3 * source + 1) != q
        or not action.admits(source, fraction)
    ):
        return False
    return not next_odd or odd_return_chart(q).contains(fraction)


def repeated_fractional_fixed_point(
    action: MahlerJointFutureAction,
) -> ExactRational | None:
    """Return the unique fixed point if its whole supplied guard admits it.

    This is a necessary fractional condition for indefinite repetition.
    Integer source, all later guards, and any prime phases remain separate.
    """
    if type(action) is not MahlerJointFutureAction:
        raise TypeError("repetition requires an exact joint action")
    action.__post_init__()
    if not action.extent:
        raise ValueError("a repeated round must have positive extent")
    scale = action.gain - action.source_modulus
    if scale <= 0:
        raise ValueError("a repeated round must expand")
    fixed = ExactRational(action.innovation, scale)
    if not action.guard.contains(fixed):
        return None
    if action.fraction_endpoint(fixed) != fixed:
        raise ArithmeticError("fractional fixed point failed its affine equation")
    return fixed
