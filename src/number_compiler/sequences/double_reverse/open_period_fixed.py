"""Bounded native fixed-point issuer for source-authenticated pure periods.

This is a fixed action, not a general periodic-orbit quotient. The incumbent
owner remains responsible for input, step and bit-budget admission.
"""

from fractions import Fraction

from number_compiler.kernels import reflected_multiply_module


def admitted_fixed_period(value: Fraction, radix: int, multiplier: int) -> bool:
    """Check the entire source period and both carry seams in one crossing."""
    module = reflected_multiply_module()
    kernel = getattr(module, "open_period_fixed_point", None)
    if not callable(kernel):
        return False
    result: object = kernel(value.numerator, value.denominator, radix, multiplier)
    if (
        type(result) is not tuple
        or len(result) != 5
        or type(result[0]) is not bool
        or type(result[1]) is not int
        or not 0 <= result[1] <= 12
        or any(type(counter) is not int or counter != 0 for counter in result[2:])
        or (result[0] and result[1] == 0)
    ):
        raise ValueError("invalid fixed-period native response")
    return result[0]
