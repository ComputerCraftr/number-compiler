"""Bounded product and integral power for exact radix-marked sources."""

from collections.abc import Iterable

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
    value: int, radix: int, multiplier: int, cut: int, scale: int, bits: int
) -> tuple[int, int]:
    """Measure the integer part before reversing the entire marked word."""
    whole = value // scale
    width = radix_width(whole, radix) if whole else 0
    return scale_product(
        multiplier,
        reverse_fixed(value, radix, width + cut),
        bits,
        label="marked reversal",
    ), width


def marked_pair(
    prefix: int, radix: int, multiplier: int, cut: int, bits: int
) -> tuple[int, int, int, int]:
    """Execute two precharged reversals at a fixed fractional width."""
    scale = radix_scale(radix, cut, bits)
    first, source_width = _marked_step(prefix, radix, multiplier, cut, scale, bits)
    numerator, first_width = _marked_step(first, radix, multiplier, cut, scale, bits)
    return numerator, scale, source_width, first_width
