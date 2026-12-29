"""Shared radix-smooth denominator decomposition."""

from fractions import Fraction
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


def radix_prefix_tail(
    source: Fraction, radix: int, cut: int
) -> tuple[int, int, int, int]:
    """Split a precharged source into a prefix, preperiod length and rational tail.

    Before the preperiod ends the returned residual numerator is unused.
    """
    h, residual = radix_factors(source.denominator, radix)
    prefix, remainder = divmod(
        source.numerator * radix ** min(cut, h), source.denominator
    )
    if cut < h:
        return prefix, h, residual, 0
    initial, excess = divmod(remainder, source.denominator // residual)
    if excess:
        raise ValueError("unresolved radix-smooth remainder")
    return prefix, h, residual, initial
