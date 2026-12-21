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


def _decimal_step_proposal(remainder: int, denominator: int) -> tuple[int, int]:
    """Propose the next source digit and remainder for the checked boundary."""
    return divmod(10 * remainder, denominator)


def _checked_decimal_step(remainder: int, denominator: int) -> tuple[int, int]:
    digit, following = _decimal_step_proposal(remainder, denominator)
    if (
        type(digit) is not int
        or type(following) is not int
        or not 0 <= digit < 10
        or not 0 <= following < denominator
        or digit * denominator + following != 10 * remainder
    ):
        raise ValueError("invalid rational source digit proposal")
    return digit, following


def _checked_pair_value(
    value: Fraction,
    whole_mask: int,
    prefix_mask: int,
    period_mask: int,
    cycle: int,
    scale: int,
    proposed: Fraction,
) -> Fraction:
    """Check the returned pair against the exact finite-prefix cycle formula."""
    mask_num = whole_mask * scale + prefix_mask * cycle + period_mask
    # Cross multiplication checks the result without a second digit traversal.
    if (
        type(proposed) is not Fraction
        or proposed * (10 * scale) != 40 * scale * value - 198 * mask_num
    ):
        raise ValueError("invalid rational pair response")
    return proposed


def _pair_proposal(value: Fraction, carry_field: Fraction) -> Fraction:
    return 2 * (2 * value - Fraction(99, 10) * carry_field)


def _repeating_right_carry(value: Fraction, max_state_bits: int) -> Fraction:
    """Produce a checked pair response from source digits and a returned cycle."""
    whole, remainder = divmod(value.numerator, value.denominator)
    prefix, tail = _decimal_factors(value.denominator)
    if tail == 1:
        raise AssertionError("repeating 2rev10 source became terminating")
    digit_cap = max_state_bits // 4
    if prefix >= digit_cap:
        raise BudgetExhausted("rational 2rev10 carry word exceeds --max-state-bits")
    prefix_mask = 0
    for _ in range(prefix):
        digit, remainder = _checked_decimal_step(remainder, value.denominator)
        prefix_mask = 10 * prefix_mask + int(digit >= 5)
    boundary = remainder
    if boundary == 0:
        raise ValueError("noncanonical terminating decimal source")
    period_mask, period = 0, 0
    while True:
        if prefix + period >= digit_cap:
            raise BudgetExhausted("rational 2rev10 carry word exceeds --max-state-bits")
        digit, remainder = _checked_decimal_step(remainder, value.denominator)
        period_mask = 10 * period_mask + int(digit >= 5)
        period += 1
        if remainder == 0:
            raise ValueError("noncanonical terminating decimal source")
        if remainder == boundary:
            break
    whole_mask, position = 0, 1
    while whole:
        whole, digit = divmod(whole, 10)
        whole_mask += int(digit >= 5) * position
        position *= 10
    cycle = 10**period - 1
    scale = 10**prefix * cycle
    carry_field = whole_mask + Fraction(prefix_mask * cycle + period_mask, scale)
    response = _pair_proposal(value, carry_field)
    checked = _checked_pair_value(
        value, whole_mask, prefix_mask, period_mask, cycle, scale, response
    )
    return checked / 2


def validate_finite_scale(seed: Fraction, scale: int, max_state_bits: int) -> None:
    """Check the canonical source scale without constructing its marked integer."""
    require_even_inputs(seed, 0, 0, max_state_bits)
    check_fraction_size(seed, max_state_bits)
    places, tail = _decimal_factors(seed.denominator)
    if (
        type(scale) is not int
        or tail != 1
        or scale != decimal_scale(places, max_state_bits)
        or scale % seed.denominator
    ):
        raise ValueError("invalid finite radix marker")


def checked_finite_marker(seed: Fraction, scale: int, max_state_bits: int) -> int:
    """Check the source's fixed radix marker before opening the integer owner."""
    validate_finite_scale(seed, scale, max_state_bits)
    integer = scale_product(seed.numerator, scale // seed.denominator, max_state_bits)
    if integer * seed.denominator != seed.numerator * scale:
        raise ValueError("finite radix marker differs from source")
    return integer


def checked_finite_readout(integer: int, scale: int) -> Fraction:
    """Check and publish the integer owner's fixed-scale value."""
    if type(integer) is not int or integer < 0 or type(scale) is not int or scale <= 0:
        raise ValueError("invalid finite radix response")
    response = Fraction(integer, scale)
    if response.numerator * scale != integer * response.denominator:
        raise ValueError("finite radix response differs from integer owner")
    return response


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
