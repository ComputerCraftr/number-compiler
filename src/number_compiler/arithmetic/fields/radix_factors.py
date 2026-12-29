"""Shared radix-smooth denominator decomposition."""

from math import gcd

from number_compiler.arithmetic.contracts.input_validation import require_integer


def radix_factors(denominator: int, radix: int) -> tuple[int, int]:
    """Return the minimal preperiod length and coprime residual denominator."""
    require_integer(denominator, "radix denominator", 1)
    require_integer(radix, "radix", 2)
    places = 0
    while (divisor := gcd(denominator, radix)) != 1:
        denominator //= divisor
        places += 1
    return places, denominator
