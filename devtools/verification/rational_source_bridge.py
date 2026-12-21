"""Check witnesses for the production 2rev10 rational source boundary.

These checks connect executable inputs to the proved formula. They are not an
Isabelle proof of the Python implementation or a runtime authorization.
"""

from dataclasses import dataclass
from fractions import Fraction

from number_compiler.sequences.double_reverse.rational import (
    _cut_prefix,
    _decimal_factors,
    _repeating_right_carry,
    check_fraction_size,
    finite_radix_scale,
    require_even_inputs,
)


@dataclass(frozen=True)
class RepeatingWitness:
    whole: int
    prefix: str
    period: str
    boundary: int


def check_repeating_pair(
    value: Fraction, witness: RepeatingWitness, *, max_state_bits: int
) -> Fraction:
    """Validate a canonical source word and compare the production pair result."""
    if type(value) is not Fraction or value < 0:
        raise ValueError("expected a nonnegative exact Fraction")
    require_even_inputs(value, 0, 0, max_state_bits)
    check_fraction_size(value, max_state_bits)
    if type(witness.whole) is not int or type(witness.boundary) is not int:
        raise ValueError("invalid integer witness")
    if not witness.period or any(
        c not in "0123456789" for c in witness.prefix + witness.period
    ):
        raise ValueError("invalid decimal witness")
    prefix_length, tail = _decimal_factors(value.denominator)
    if tail == 1 or len(witness.prefix) != prefix_length:
        raise ValueError("wrong repeating branch or prefix length")
    if len(witness.prefix) + len(witness.period) > max_state_bits // 4:
        raise ValueError("witness exceeds production digit budget")
    whole, remainder = divmod(value.numerator, value.denominator)
    if whole != witness.whole:
        raise ValueError("wrong whole part")
    prefix_mask, boundary = _cut_prefix(remainder, value.denominator, prefix_length)
    derived_prefix_mask = 0
    for ch in witness.prefix:
        digit, remainder = divmod(10 * remainder, value.denominator)
        if digit != int(ch):
            raise ValueError("prefix differs from source")
        derived_prefix_mask = 10 * derived_prefix_mask + (digit >= 5)
    if derived_prefix_mask != prefix_mask:
        raise AssertionError("production prefix mask differs from source digits")
    if remainder != boundary or boundary != witness.boundary:
        raise ValueError("wrong cycle boundary")
    period_mask = 0
    for index, ch in enumerate(witness.period):
        digit, remainder = divmod(10 * remainder, value.denominator)
        if digit != int(ch):
            raise ValueError("period differs from source")
        period_mask = 10 * period_mask + (digit >= 5)
        if remainder == boundary and index + 1 != len(witness.period):
            raise ValueError("period is not minimal")
    if remainder != boundary:
        raise ValueError("period does not return")
    integral_mask, position, current = 0, 1, whole
    while current:
        current, digit = divmod(current, 10)
        integral_mask += (digit >= 5) * position
        position *= 10
    cycle = 10 ** len(witness.period) - 1
    field = integral_mask + Fraction(
        prefix_mask * cycle + period_mask, 10**prefix_length * cycle
    )
    expected = 2 * (2 * value - Fraction(99, 10) * field)
    actual = 2 * _repeating_right_carry(value, max_state_bits)
    if actual != expected:
        raise AssertionError("production carry differs from checked source witness")
    return actual


def check_finite_marker(value: Fraction, *, max_state_bits: int) -> tuple[int, int]:
    """Verify the marker and exact initial integer used by the finite owner."""
    scale = finite_radix_scale(value, max_state_bits)
    if scale is None:
        raise ValueError("source has a nonterminating decimal expansion")
    if scale % value.denominator:
        raise AssertionError("finite marker does not contain the denominator")
    integer = value.numerator * (scale // value.denominator)
    if Fraction(integer, scale) != value:
        raise AssertionError("finite marker does not represent the source")
    return integer, scale
