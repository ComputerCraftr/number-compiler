"""Literal fixed-width rational reversal for bounded differential tests."""

from fractions import Fraction


def literal_physical_cut(
    source: Fraction, radix: int, multiplier: int, cut: int
) -> Fraction:
    """Reverse the integer and exactly ``cut`` fractional source digits."""
    whole = source.numerator // source.denominator
    width = 0
    while whole:
        whole //= radix
        width += 1
    value = source.numerator * radix**cut // source.denominator
    reversed_value = 0
    for _ in range(width + cut):
        value, digit = divmod(value, radix)
        reversed_value = radix * reversed_value + digit
    assert value == 0
    return Fraction(multiplier * reversed_value, radix**cut)
