"""Exact two-tick right/left carry on a radix-marked rational source."""

from fractions import Fraction

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted


def check_fraction_size(
    value: Fraction,
    max_state_bits: int,
    message: str = "rational 2rev10 state exceeds --max-state-bits",
) -> None:
    if (
        max(value.numerator.bit_length(), value.denominator.bit_length())
        > max_state_bits
    ):
        raise BudgetExhausted(message)


def _decimal_factors(denominator: int) -> tuple[int, int]:
    twos = (denominator & -denominator).bit_length() - 1
    denominator >>= twos
    fives = 0
    while denominator % 5 == 0:
        denominator //= 5
        fives += 1
    return max(twos, fives), denominator


def scale_product(left: int, right: int, limit: int) -> int:
    require_integer(left, "scale multiplicand", 0)
    require_integer(right, "scale factor", 0)
    require_integer(limit, "maximum 2rev10 state bits", 1)
    if not left or not right:
        return 0
    bits = left.bit_length() + right.bit_length()
    if bits - 1 > limit or (bits > limit and left > ((1 << limit) - 1) // right):
        raise BudgetExhausted("2rev10 scaled value exceeds --max-state-bits")
    return left * right


def decimal_scale(power: int, max_state_bits: int) -> int:
    """Construct a decimal scale without first allocating an over-budget power."""
    require_integer(power, "decimal places", 0)
    require_integer(max_state_bits, "maximum 2rev10 state bits", 1)
    if power * 3 >= max_state_bits:
        raise BudgetExhausted("2rev10 decimal scale exceeds --max-state-bits")
    # Bound every scale product before allocation, even near the cap.
    scale = 1
    factor = 10
    while power:
        if power & 1:
            scale = scale_product(scale, factor, max_state_bits)
        power >>= 1
        if power:
            factor = scale_product(factor, factor, max_state_bits)
    return scale


def finite_radix_scale(seed: Fraction, max_state_bits: int) -> int | None:
    """Return the power-of-ten marker for a terminating seed, if it fits."""
    require_even_inputs(seed, 0, 0, max_state_bits)
    check_fraction_size(seed, max_state_bits)
    places, tail = _decimal_factors(seed.denominator)
    if tail != 1:
        return None
    return decimal_scale(places, max_state_bits)


def _cut_prefix(remainder: int, denominator: int, extent: int) -> tuple[int, int]:
    carry_mask = 0
    for _ in range(extent):
        digit, remainder = divmod(10 * remainder, denominator)
        carry_mask = 10 * carry_mask + int(digit >= 5)
    return carry_mask, remainder


def _repeating_right_carry(value: Fraction, max_state_bits: int) -> Fraction:
    """Compute B(x)=2x-(99/10)C, with C the outgoing carry digit field."""
    whole, remainder = divmod(value.numerator, value.denominator)
    prefix, tail = _decimal_factors(value.denominator)
    if tail == 1:
        raise AssertionError("repeating 2rev10 source became terminating")
    # Four bits per decimal position conservatively bounds the exact place
    # values constructed to recover the rational carry field.
    digit_cap = max_state_bits // 4
    if prefix >= digit_cap:
        raise BudgetExhausted("rational 2rev10 carry word exceeds --max-state-bits")
    carry_mask, boundary = _cut_prefix(remainder, value.denominator, prefix)
    period_mask, period, remainder = 0, 0, boundary
    while True:
        if prefix + period >= digit_cap:
            raise BudgetExhausted("rational 2rev10 carry word exceeds --max-state-bits")
        digit, remainder = divmod(10 * remainder, value.denominator)
        period_mask = 10 * period_mask + int(digit >= 5)
        period += 1
        if remainder == boundary:
            break
    integral_mask = 0
    position = 1
    while whole:
        whole, digit = divmod(whole, 10)
        integral_mask += int(digit >= 5) * position
        position *= 10
    cycle = 10**period - 1
    carry_field = integral_mask + Fraction(
        carry_mask * cycle + period_mask, 10**prefix * cycle
    )
    return 2 * value - Fraction(99, 10) * carry_field


def iterate_repeating(seed: Fraction, ticks: int, max_state_bits: int) -> Fraction:
    """Evaluate physical pairs in the original double-after-reverse orientation."""
    require_even_inputs(seed, ticks, ticks, max_state_bits)
    check_fraction_size(seed, max_state_bits)
    value = seed
    for _ in range(ticks // 2):
        right = _repeating_right_carry(value, max_state_bits)
        check_fraction_size(right, max_state_bits)
        value = 2 * right
        check_fraction_size(value, max_state_bits)
    return value


def require_even_inputs(
    seed: Fraction, ticks: int, max_steps: int, max_state_bits: int
) -> None:
    if type(seed) is not Fraction or seed < 0:
        raise ValueError("rational 2rev10 seed must be a nonnegative exact Fraction")
    require_integer(ticks, "2rev10 physical tick", 0)
    require_integer(max_steps, "maximum 2rev10 steps", 0)
    require_integer(max_state_bits, "maximum 2rev10 state bits", 1)
    if ticks % 2:
        raise ValueError("rational 2rev10 requires an even physical tick")
    if ticks > max_steps:
        raise BudgetExhausted("rational 2rev10 tick exceeds --max-steps")
