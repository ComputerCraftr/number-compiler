"""Exact two-tick right/left carry on a radix-marked rational source."""

import os
from collections.abc import Callable
from fractions import Fraction
from math import gcd

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix_scale import radix_scale as radix_scale
from number_compiler.arithmetic.fields.radix_scale import scale_product as scale_product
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


def decimal_factors(denominator: int) -> tuple[int, int]:
    return radix_factors(denominator, 10)


def decimal_scale(power: int, max_state_bits: int) -> int:
    """Construct a decimal scale without first allocating an over-budget power."""
    require_integer(power, "decimal places", 0)
    require_integer(max_state_bits, "maximum 2rev10 state bits", 1)
    if power * 3 >= max_state_bits:
        raise BudgetExhausted("2rev10 decimal scale exceeds --max-state-bits")
    return radix_scale(10, power, max_state_bits, label="2rev10")


def finite_radix_scale(seed: Fraction, max_state_bits: int) -> int | None:
    """Return the power-of-ten marker for a terminating seed, if it fits."""
    require_even_inputs(seed, 0, 0, max_state_bits)
    check_fraction_size(seed, max_state_bits)
    places, tail = decimal_factors(seed.denominator)
    if tail != 1:
        return None
    return decimal_scale(places, max_state_bits)


def cut_prefix(remainder: int, denominator: int, extent: int) -> tuple[int, int]:
    carry_mask = 0
    for _ in range(extent):
        digit, remainder = _checked_decimal_step(remainder, denominator)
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


def repeating_right_carry(value: Fraction, max_state_bits: int) -> Fraction:
    """Produce the checked decimal right-carry action from the shared owner."""
    if decimal_factors(value.denominator)[1] == 1:
        raise AssertionError("repeating 2rev10 source became terminating")
    return radix_repeating_pair(value, 10, 2, max_state_bits) / 2


def require_radix_domain(radix: int, multiplier: int) -> None:
    require_integer(radix, "radix", 2)
    require_integer(multiplier, "multiplier", 1)
    if (radix, multiplier) not in ((10, 2), (10, 5), (6, 2), (6, 3), (14, 2)):
        raise ValueError("unsupported radix-marked reversal family")


def require_radix_tick(
    ticks: int, max_steps: int, max_bits: int, *, decimal: bool = False
) -> None:
    """Validate a physical even tick and its resource limits for any source."""
    prefix = "2rev10 " if decimal else ""
    require_integer(ticks, f"{prefix}physical tick", 0)
    require_integer(max_steps, f"maximum {prefix}steps", 0)
    require_integer(max_bits, f"maximum {prefix}state bits", 1)
    if ticks % 2:
        raise ValueError(
            "rational 2rev10 requires an even physical tick"
            if decimal
            else "radix-marked reversal requires an even physical tick"
        )
    if ticks > max_steps:
        raise BudgetExhausted(
            "rational 2rev10 tick exceeds --max-steps"
            if decimal
            else "physical tick exceeds --max-steps"
        )


def require_radix_inputs(
    seed: Fraction, ticks: int, max_steps: int, max_bits: int
) -> None:
    if type(seed) is not Fraction or seed < 0:
        raise ValueError("seed must be a nonnegative exact fraction")
    require_radix_tick(ticks, max_steps, max_bits)
    _fraction_cap(seed, max_bits)


def _fraction_cap(value: Fraction, max_bits: int) -> None:
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > max_bits:
        raise BudgetExhausted("radix-marked state exceeds --max-state-bits")


def radix_factors(denominator: int, radix: int) -> tuple[int, int]:
    """Find the minimal preperiod bound and remaining coprime denominator."""
    require_integer(denominator, "radix denominator", 1)
    require_integer(radix, "radix", 2)
    places = 0
    while (divisor := gcd(denominator, radix)) != 1:
        denominator //= divisor
        places += 1
    return places, denominator


def _next(remainder: int, denominator: int, radix: int) -> tuple[int, int]:
    if radix == 10:
        return _checked_decimal_step(remainder, denominator)
    digit, following = divmod(radix * remainder, denominator)
    if not (0 <= digit < radix and 0 <= following < denominator):
        raise ValueError("invalid rational digit proposal")
    if digit * denominator + following != radix * remainder:
        raise ValueError("rational digit proposal does not match source")
    return digit, following


def rational_window(
    value: Fraction, radix: int, start: int, count: int
) -> tuple[int, ...]:
    """Read only the requested places of a checked nonnegative endpoint.

    Skip the fractional prefix by advancing its remainder modulo the
    denominator. Integer places above the numerator's bit width are zero,
    so a distant negative coordinate never creates a giant power.
    """
    from number_compiler.arithmetic.fields.radix import digits_lsd

    whole, remainder = divmod(value.numerator, value.denominator)
    integer_count = min(count, max(0, 1 - start))
    digits: list[int] = []
    if integer_count:
        shift = 1 - start - integer_count
        # A variable reverse-add radix can be wider than the entire endpoint.
        digit_bits = radix.bit_length() - 1
        block = 0 if shift * digit_bits >= whole.bit_length() else whole // radix**shift
        if integer_count * digit_bits < block.bit_length():
            block %= radix**integer_count
        digits.extend(reversed(digits_lsd(block, radix, integer_count)))
    if start > 1 and remainder:
        remainder = (
            remainder * pow(radix, start - 1, value.denominator) % value.denominator
        )
    for _ in range(count - integer_count):
        digit, remainder = _next(remainder, value.denominator, radix)
        digits.append(digit)
    return tuple(digits)


def _canonical_period(
    value: Fraction,
    radix: int,
    max_bits: int,
    digit_map: Callable[[int], int],
    *,
    keep_prefix: bool,
) -> tuple[int, int, int, int, int]:
    """Check the canonical preperiod, first-return phase and exact period width."""
    whole, remainder = divmod(value.numerator, value.denominator)
    prefix, residual = radix_factors(value.denominator, radix)
    if residual == 1:
        raise ValueError("terminating source requires its fixed marker")
    cap = max_bits // radix.bit_length()
    if prefix >= cap:
        raise BudgetExhausted("radix period exceeds --max-state-bits")
    before = 0
    for _ in range(prefix):
        digit, remainder = _next(remainder, value.denominator, radix)
        if keep_prefix:
            before = radix * before + digit_map(digit)
    boundary = remainder
    if not boundary:
        raise ValueError("noncanonical terminating source")
    period_value = 0
    width = 0
    while True:
        if prefix + width >= cap:
            raise BudgetExhausted("radix period exceeds --max-state-bits")
        digit, remainder = _next(remainder, value.denominator, radix)
        period_value = radix * period_value + digit_map(digit)
        width += 1
        if not remainder:
            raise ValueError("noncanonical terminating source")
        if remainder == boundary:
            return whole, prefix, before, period_value, width


# Upper bound on each newly formed integer in the optional raw-field path.
# This bounds integer magnitude, not allocator overhead or total process RSS.
_OPEN_FIELD_INTERMEDIATE_BITS = 8192


def _open_field_intermediate_bits(
    value: Fraction, radix: int, multiplier: int, carry_num: int, scale: int
) -> int:
    """Bound every new field/cross-check integer before allocating products."""
    a = value.numerator.bit_length()
    d = value.denominator.bit_length()
    b = radix.bit_length()
    k = multiplier.bit_length()
    n = carry_num.bit_length()
    s = scale.bit_length()
    denominator = d + b + s
    right_numerator = max(k + a + b + s, 2 * b + n + d) + 1
    pair_numerator = k + right_numerator
    identity_left = pair_numerator + b + s + d
    identity_right = denominator + max(2 * k + b + s + a, k + 2 * b + n + d) + 1
    candidate_check = b + s + denominator + 1
    return max(
        denominator,
        right_numerator,
        pair_numerator,
        identity_left,
        identity_right,
        candidate_check,
    )


def _checked_open_field_ratio(
    value: Fraction,
    radix: int,
    multiplier: int,
    carry_num: int,
    scale: int,
    max_bits: int,
) -> tuple[int, int] | None:
    """Normalize checked fields only within a fixed pre-allocation envelope."""
    if (
        _open_field_intermediate_bits(value, radix, multiplier, carry_num, scale)
        > _OPEN_FIELD_INTERMEDIATE_BITS
    ):
        return None
    denominator = value.denominator * radix * scale
    numerator = (
        multiplier * value.numerator * radix * scale
        - (radix * radix - 1) * carry_num * value.denominator
    )
    divisor = gcd(numerator, denominator)
    right_num, right_den = numerator // divisor, denominator // divisor
    if max(right_num.bit_length(), right_den.bit_length()) > max_bits:
        raise BudgetExhausted("radix-marked state exceeds --max-state-bits")
    pair_num = multiplier * right_num
    divisor = gcd(pair_num, right_den)
    pair_num, pair_den = pair_num // divisor, right_den // divisor
    if pair_num * radix * scale * value.denominator != pair_den * (
        multiplier * multiplier * radix * scale * value.numerator
        - multiplier * (radix * radix - 1) * carry_num * value.denominator
    ):
        raise ValueError("radix pair response differs from checked carry field")
    if max(pair_num.bit_length(), pair_den.bit_length()) > max_bits:
        raise BudgetExhausted("radix-marked state exceeds --max-state-bits")
    return pair_num, pair_den


def radix_repeating_pair(
    value: Fraction, radix: int, multiplier: int, max_bits: int
) -> Fraction:
    """Check the ordered right-carry/left-multiply action on a repeating tail."""
    require_radix_domain(radix, multiplier)
    require_radix_inputs(value, 0, 0, max_bits)
    if (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE") == "1"
        and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H") != "1"
    ):
        from number_compiler.sequences.double_reverse.open_period_source import (
            try_open_period_source,
        )

        candidate = try_open_period_source(
            value, radix, multiplier, max_bits, _checked_open_field_ratio
        )
        if candidate is not None:
            return candidate
    action: Callable[[bytes, int, int, bool], object] | None = None
    window: bytearray | None = None
    if (radix, multiplier) in {
        (6, 2),
        (6, 3),
        (10, 5),
        (14, 2),
    } and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H") == "1":
        from number_compiler.sequences.double_reverse.open_h_pair import (
            resolve_open_h_pair,
        )

        action = resolve_open_h_pair()
        if action is not None:
            window = bytearray((0,))
    response = OrderedRadixResponse(radix, multiplier)
    digit_map: Callable[[int], int] = response.carries.__getitem__
    if window is not None:

        def capture(digit: int) -> int:
            assert window is not None
            if len(window) < 513:
                window.append(digit)
            return response.carries[digit]

        digit_map = capture
    try:
        threshold = radix // multiplier
        whole, prefix, before, period_digits, period = _canonical_period(
            value, radix, max_bits, digit_map, keep_prefix=True
        )
        if window is not None:
            window[0] = whole % radix
        whole_carry, place = 0, 1
        while whole:
            whole, digit = divmod(whole, radix)
            whole_carry += (digit // threshold) * place
            place *= radix
        cycle = radix_scale(radix, period, max_bits) - 1
        scale = scale_product(
            radix_scale(radix, prefix, max_bits), cycle, max_bits, label="radix"
        )
        carry_num = whole_carry * scale + before * cycle + period_digits
        ratio_attempted = False
        if window is not None and action is not None:
            ratio = _checked_open_field_ratio(
                value, radix, multiplier, carry_num, scale, max_bits
            )
            if ratio is not None:
                from number_compiler.sequences.double_reverse.radix_period_h import (
                    checked_open_period_ratio,
                )

                pair_num, pair_den = ratio
                ratio_attempted = True
                verified = checked_open_period_ratio(
                    window,
                    prefix,
                    period,
                    scale,
                    cycle,
                    pair_num,
                    pair_den,
                    response,
                    action,
                    max_bits,
                )
                if verified:
                    return Fraction(pair_num, pair_den)
        carry = Fraction(carry_num, scale)
        right = multiplier * value - Fraction(radix * radix - 1, radix) * carry
        _fraction_cap(right, max_bits)
        pair = multiplier * right
        if radix == 10 and multiplier == 2:
            pair = _checked_pair_value(
                value,
                whole_carry,
                before,
                period_digits,
                cycle,
                scale,
                _pair_proposal(value, carry),
            )
        if pair * (radix * scale) != (
            multiplier * multiplier * radix * scale * value
            - multiplier * (radix * radix - 1) * carry_num
        ):
            raise ValueError("radix pair response differs from checked carry field")
        _fraction_cap(pair, max_bits)
        if window is not None and action is not None and not ratio_attempted:
            from number_compiler.sequences.double_reverse.radix_period_h import (
                checked_open_period_response,
            )

            checked_open = checked_open_period_response(
                window, prefix, period, scale, cycle, pair, response, action, max_bits
            )
            if checked_open is not None:
                return checked_open
        return pair
    finally:
        if window is not None:
            window.clear()


def evaluate_radix_rational(
    seed: Fraction,
    ticks: int,
    radix: int,
    multiplier: int,
    *,
    max_steps: int,
    max_bits: int,
    integer_owner: Callable[[int, int, int, int], int],
) -> Fraction:
    """Use an existing integer owner for finite markers and checked repeating pairs."""
    require_radix_domain(radix, multiplier)
    require_radix_inputs(seed, ticks, max_steps, max_bits)
    places, residual = radix_factors(seed.denominator, radix)
    if residual != 1:
        # This optional fixed-point issuer is independent of the single-pair
        # open-H flag. Its narrow admission keeps all incumbent intermediate
        # budgets above the maximum of its at-most-twelve-digit source.
        if (
            ticks >= 16
            and max_bits >= 128
            and places == 0
            and 0 < seed.numerator < seed.denominator <= 1_000_000
            and (radix, multiplier) in {(6, 2), (6, 3), (10, 5), (14, 2)}
            and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED") == "1"
        ):
            from number_compiler.sequences.double_reverse.open_period_fixed import (
                admitted_fixed_period,
            )

            if admitted_fixed_period(seed, radix, multiplier, _next):
                return seed
        for _ in range(ticks // 2):
            following = radix_repeating_pair(seed, radix, multiplier, max_bits)
            if following == seed:
                return seed
            seed = following
        return seed
    scale = radix_scale(radix, places, max_bits)
    if scale % seed.denominator:
        raise ValueError("invalid finite radix marker")
    if not ticks:
        return seed
    source = scale_product(
        seed.numerator, scale // seed.denominator, max_bits, label="radix"
    )
    if source * seed.denominator != seed.numerator * scale:
        raise ValueError("finite marker differs from source")
    result = integer_owner(source, ticks, radix, multiplier)
    if type(result) is not int or result < 0 or result.bit_length() > max_bits:
        raise ValueError("invalid integer owner response")
    return Fraction(result, scale)


def _bounded_radix_reverse(value: int, radix: int, max_bits: int) -> int:
    """Reverse the canonical integer word while checking every prefix."""
    result = 0
    while value:
        value, digit = divmod(value, radix)
        result = scale_product(result, radix, max_bits, label="reverse-add")
        if result.bit_length() >= max_bits and digit > ((1 << max_bits) - 1) - result:
            raise BudgetExhausted("reverse-add digit prefix exceeds --max-state-bits")
        result += digit
        if result.bit_length() > max_bits:
            raise BudgetExhausted("reverse-add digit prefix exceeds --max-state-bits")
    return result


def periodic_reverse_add_step(value: Fraction, radix: int, max_bits: int) -> Fraction:
    """Reverse the canonical whole-period cut in its anchored physical width."""
    if type(value) is not Fraction or value < 0:
        raise ValueError("reverse-add seed must be a nonnegative exact Fraction")
    require_integer(radix, "reverse-add radix", 2)
    require_integer(max_bits, "maximum state bits", 1)
    _fraction_cap(value, max_bits)
    if radix.bit_length() > max_bits:
        raise BudgetExhausted("reverse-add radix exceeds --max-state-bits")
    whole, _prefix, _before, period_value, width = _canonical_period(
        value, radix, max_bits, lambda digit: digit, keep_prefix=False
    )
    reversed_period = 0
    remaining = period_value
    for _ in range(width):
        remaining, digit = divmod(remaining, radix)
        reversed_period = (
            scale_product(reversed_period, radix, max_bits, label="reverse-add") + digit
        )
    integer_width = 0
    while whole:
        whole //= radix
        integer_width += 1
    shifted = scale_product(
        reversed_period,
        radix_scale(radix, integer_width, max_bits),
        max_bits,
        label="reverse-add",
    )
    denominator = radix_scale(radix, width, max_bits) - 1
    result = value + Fraction(shifted, denominator)
    _fraction_cap(result, max_bits)
    return result


def evaluate_rational_reverse_add(
    seed: Fraction,
    ticks: int,
    radix: int,
    *,
    max_steps: int,
    max_bits: int,
    integer_step: Callable[[int, int], int],
) -> Fraction:
    """Reissue a canonical period each tick or retain a terminating marker."""
    if type(seed) is not Fraction or seed < 0:
        raise ValueError("reverse-add seed must be a nonnegative exact Fraction")
    require_integer(ticks, "reverse-add tick", 0)
    require_integer(radix, "reverse-add radix", 2)
    require_integer(max_steps, "maximum reverse-add steps", 0)
    require_integer(max_bits, "maximum state bits", 1)
    if ticks > max_steps:
        raise BudgetExhausted("reverse-add tick exceeds --max-steps")
    _fraction_cap(seed, max_bits)
    value = seed
    for index in range(ticks):
        places, residual = radix_factors(value.denominator, radix)
        if residual != 1:
            value = periodic_reverse_add_step(value, radix, max_bits)
            continue
        scale = radix_scale(radix, places, max_bits)
        if scale % value.denominator:
            raise ValueError("invalid reverse-add finite marker")
        marked = scale_product(
            value.numerator, scale // value.denominator, max_bits, label="reverse-add"
        )
        if marked * value.denominator != value.numerator * scale:
            raise ValueError("reverse-add finite marker differs from source")
        for _ in range(ticks - index):
            reversed_value = _bounded_radix_reverse(marked, radix, max_bits)
            if max(marked.bit_length(), reversed_value.bit_length()) >= max_bits:
                if reversed_value > ((1 << max_bits) - 1) - marked:
                    raise BudgetExhausted("reverse-add value exceeds --max-state-bits")
            expected = marked + reversed_value
            marked = integer_step(marked, radix)
            if type(marked) is not int or marked != expected:
                raise ValueError("reverse-add integer owner response differs")
        return Fraction(marked, scale)
    return value


def validate_finite_scale(seed: Fraction, scale: int, max_state_bits: int) -> None:
    """Check the canonical source scale without constructing its marked integer."""
    require_even_inputs(seed, 0, 0, max_state_bits)
    check_fraction_size(seed, max_state_bits)
    places, tail = decimal_factors(seed.denominator)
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
        right = repeating_right_carry(value, max_state_bits)
        check_fraction_size(right, max_state_bits)
        following = 2 * right
        check_fraction_size(following, max_state_bits)
        if following == value:
            return value
        value = following
    return value


def require_even_inputs(
    seed: Fraction, ticks: int, max_steps: int, max_state_bits: int
) -> None:
    if type(seed) is not Fraction or seed < 0:
        raise ValueError("rational 2rev10 seed must be a nonnegative exact Fraction")
    require_radix_tick(ticks, max_steps, max_state_bits, decimal=True)
