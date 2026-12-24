"""Bounded native fixed-point issuer for source-authenticated pure periods.

This is a fixed action, not a general periodic-orbit quotient. The incumbent
owner remains responsible for input, step and bit-budget admission.
"""

from collections.abc import Callable
from fractions import Fraction
from typing import cast

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.kernels import reflected_multiply_module


def admitted_fixed_period(
    value: Fraction,
    radix: int,
    multiplier: int,
    source_step: Callable[[int, int, int], tuple[int, int]],
) -> bool:
    """Check the entire source period and both carry seams in one crossing."""
    module = reflected_multiply_module()
    kernel = getattr(module, "open_period_fixed_point", None)
    if not callable(kernel):
        return False
    result: object = kernel(value.numerator, value.denominator, radix, multiplier)
    if type(result) is not tuple:
        raise ValueError("invalid fixed-period native response")
    result = cast(tuple[object, ...], result)
    if (
        len(result) != 5
        or type(result[0]) is not bool
        or type(result[1]) is not int
        or not 0 <= result[1] <= 12
        or any(type(counter) is not int or counter != 0 for counter in result[2:])
        or (result[0] and result[1] == 0)
    ):
        raise ValueError("invalid fixed-period native response")
    if not result[0]:
        return False
    # The native result is a proposal. Independently replay only its bounded
    # source period through the existing checked remainder owner and verify
    # the exact carry-field identity. This is not a temporal orbit scan.
    marks = OrderedRadixResponse(radix, multiplier).carries
    remainder = value.numerator
    carry = 0
    scale = 1
    for index in range(result[1]):
        digit, remainder = source_step(remainder, value.denominator, radix)
        carry = carry * radix + marks[digit]
        scale *= radix
        if (remainder == value.numerator) != (index + 1 == result[1]):
            raise ValueError("invalid fixed-period source return")
    scale -= 1
    left = multiplier * multiplier * radix * scale * value.numerator
    right = multiplier * (radix * radix - 1) * carry * value.denominator
    if left - right != value.numerator * radix * scale:
        raise ValueError(
            "fixed-period native response differs from checked carry field"
        )
    return True
