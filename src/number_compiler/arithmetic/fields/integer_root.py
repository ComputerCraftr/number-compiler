"""Exact integer roots with bounded power comparisons."""

from collections.abc import Callable
from math import isqrt

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted


def _power_at_most(base: int, exponent: int, limit: int) -> bool:
    """Compare a positive power without allocating a product above limit."""
    result = 1
    factor = base
    while exponent:
        if exponent & 1:
            if result > limit // factor:
                return False
            result *= factor
        exponent //= 2
        if exponent:
            if factor > limit // factor:
                return False
            factor *= factor
    return True


def integer_root(
    value: int,
    degree: int,
    *,
    sqrt_floor: Callable[[int], int] = isqrt,
    max_bits: int | None = None,
) -> int:
    """Return floor(value**(1/degree)) without floating-point arithmetic."""
    require_integer(value, "integer root radicand", 0)
    require_integer(degree, "root degree", 1, 64)
    if max_bits is not None:
        require_integer(max_bits, "integer root state bits", 1)
        if value.bit_length() > max_bits:
            raise BudgetExhausted("integer root exceeds state budget")
    if value < 2 or degree == 1:
        return value
    if degree == 2:
        return sqrt_floor(value)
    low, high = 0, (1 << ((value.bit_length() + degree - 1) // degree)) + 1
    while low + 1 < high:
        mid = (low + high) // 2
        if (
            mid**degree <= value
            if max_bits is None
            else _power_at_most(mid, degree, value)
        ):
            low = mid
        else:
            high = mid
    return low
