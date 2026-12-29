"""Bounded product and integral power for exact radix-marked sources."""

import os
from collections.abc import Callable, Iterable
from functools import cache

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import (
    digits_lsd,
    radix_width,
    value_from_lsd_digits,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted


def scale_product(left: int, right: int, limit: int, *, label: str = "2rev10") -> int:
    require_integer(left, "scale multiplicand", 0)
    require_integer(right, "scale factor", 0)
    require_integer(limit, f"maximum {label} state bits", 1)
    if not left or not right:
        return 0
    bits = left.bit_length() + right.bit_length()
    if bits - 1 > limit or (bits > limit and left > ((1 << limit) - 1) // right):
        raise BudgetExhausted(f"{label} scaled value exceeds --max-state-bits")
    return left * right


def radix_scale(radix: int, power: int, max_bits: int, *, label: str = "radix") -> int:
    require_integer(radix, "radix", 2)
    require_integer(power, "radix places", 0)
    require_integer(max_bits, "maximum state bits", 1)
    if power * (radix.bit_length() - 1) >= max_bits:
        raise BudgetExhausted("radix scale exceeds --max-state-bits")
    # For positive powers radix**power is below 2**(power * bit_length).
    # Zero yields one. If this upper bound fits, so do all original
    # intermediates; near the cap retain their exact first-refusal behavior.
    if power * radix.bit_length() <= max_bits:
        return int(radix**power)
    scale, factor = 1, radix
    while power:
        if power & 1:
            scale = scale_product(scale, factor, max_bits, label=label)
        power >>= 1
        if power:
            factor = scale_product(factor, factor, max_bits, label=label)
    return scale


def bounded_radix_value(digits: Iterable[int], radix: int, bits: int) -> int:
    """Read a canonical low-first stream without forming an oversized value.

    The remaining allowance at place j is floor(limit / radix**j), less
    the borrow from lower places. Check it before multiplying the digit.
    """
    require_integer(radix, "radix", 2)
    require_integer(bits, "maximum output bits", 0)
    remaining = (1 << bits) - 1
    value, weight = 0, 1
    for digit in digits:
        require_integer(digit, "radix digit", 0, radix - 1)
        if digit > remaining:
            raise BudgetExhausted("radix value exceeds the bit cap")
        value += digit * weight
        remaining = (remaining - digit) // radix
        if remaining:
            weight *= radix
    return value


def reverse_fixed(value: int, radix: int, width: int) -> int:
    """Reverse all allocated positions, including leading zero digits."""
    digits = digits_lsd(value, radix, width)
    return value_from_lsd_digits(reversed(digits), radix)


def _marked_step(
    value: int,
    radix: int,
    multiplier: int,
    cut: int,
    scale: int,
    bits: int,
    charge: Callable[[int], None],
    proposal: Callable[[], object] | None,
) -> tuple[int, int]:
    """Measure the integer part before reversing the entire marked word."""
    whole = value // scale
    width = radix_width(whole, radix) if whole else 0
    places = width + cut
    if places * radix.bit_length() <= bits:
        reversed_value = reverse_fixed(value, radix, places)
    else:
        # Near the state cap, check the exact fixed-width value as it is
        # assembled. Leading zero positions remain part of the word.
        reversed_value = bounded_radix_value(
            reversed(digits_lsd(value, radix, places)), radix, bits
        )
    expected = scale_product(
        multiplier,
        reversed_value,
        bits,
        label="marked reversal",
    )
    if (
        proposal is not None
        and value.bit_length() <= 63
        and places * radix.bit_length() + multiplier.bit_length() <= 63
    ):
        # Bind the bounded proposal to this exact source and reserve its work
        # before loading an optional native module.
        charge(8 * (places + 1) * 64**2)
        action = proposal()
        if callable(action):
            result: object = action(value, radix, multiplier, places)
            if type(result) is not int or result != expected:
                raise ValueError("native marked action differs from checked source")
            return result, width
    return expected, width


def marked_action(
    prefix: int,
    radix: int,
    multiplier: int,
    cut: int,
    bits: int,
    ticks: int,
    charge: Callable[[int], None],
) -> tuple[int, int, int, int, int]:
    """Advance the complete marked integer, skipping only certified returns.

    The issuer precharges the first two steps. Later reversals pay before
    digit extraction. For fixed geometry and fractional scale, equality of
    numerators implies equality of integer widths and all future actions.
    Brent's doubling checkpoints retain only one previous numerator.
    """
    require_integer(ticks, "physical ticks", 1)
    if ticks > 2:
        charge(ticks.bit_length() ** 2)
    scale = radix_scale(radix, cut, bits)
    proposal = None
    if os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE") == "1":

        @cache
        def load_step() -> object:
            from number_compiler.kernels import reflected_multiply_module

            return getattr(reflected_multiply_module(), "marked_fixed_step", None)

        proposal = load_step

    value, source_width = _marked_step(
        prefix, radix, multiplier, cut, scale, bits, charge, proposal
    )
    whole = value // scale
    first_width = radix_width(whole, radix) if whole else 0
    anchor, span, distance = value, 1, 0
    remaining = ticks - 1
    skipped = 0
    while remaining:
        if remaining < ticks - 1:
            size = max(value.bit_length(), scale.bit_length()) + radix.bit_length() + 1
            charge(8 * (size + 1) ** 3 + ticks.bit_length() ** 2)
        value, _ = _marked_step(
            value, radix, multiplier, cut, scale, bits, charge, proposal
        )
        remaining -= 1
        distance += 1
        if value == anchor:
            jump = remaining - remaining % distance
            remaining -= jump
            skipped += jump
        elif distance == span:
            anchor, span, distance = value, 2 * span, 0
    return value, scale, source_width, first_width, skipped
