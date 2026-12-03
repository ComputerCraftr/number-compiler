"""A source-selected finite Mahler digit edge."""

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True, slots=True)
class DigitSafetyEdge:
    """The exact one-step port and half-open guard for one source residue."""

    source_residue: int
    origin: tuple[int, int]
    destination: int
    carry15: int
    lower: Fraction
    upper: Fraction


def select_digit_edge(source: int, tail: Fraction) -> DigitSafetyEdge | None:
    """Select the edge only when this exact source and tail admit it."""
    if type(source) is not int or source <= 0 or type(tail) is not Fraction:
        raise ValueError("digit edge requires a positive source and exact fraction")
    if not 0 <= tail < Fraction(1, 2):
        return None
    digit = 10 * tail.numerator // tail.denominator
    carry = 15 * tail.numerator // tail.denominator
    parity = source & 1
    next_digit = carry - 5 * parity
    if not 0 <= next_digit < 5:
        return None
    lower = max(Fraction(digit, 10), Fraction(carry, 15), Fraction(parity, 3))
    upper = min(
        Fraction(digit + 1, 10),
        Fraction(carry + 1, 15),
        Fraction(parity + 1, 3),
        Fraction(1, 2),
    )
    if not lower <= tail < upper:
        raise ArithmeticError("digit edge lost its half-open source guard")
    source_residue = source % 20
    next_integer = (3 * source_residue + parity) // 2 % 10
    return DigitSafetyEdge(
        source_residue,
        (10 * (source % 10) + digit, source // 10 % 2),
        10 * next_integer + next_digit,
        carry,
        lower,
        upper,
    )
