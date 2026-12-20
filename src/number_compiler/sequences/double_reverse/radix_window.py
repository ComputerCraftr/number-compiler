"""Exact open-tail windows for the original two-tick decimal carry rule."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.parent_relative_rails import (
    relative_cell_with_carry,
)
from number_compiler.sequences.double_reverse.rational import (
    check_fraction_size,
    require_even_inputs,
)


@dataclass(frozen=True, slots=True)
class RootSeed:
    """An exact algebraic root; no floating-point approximation is accepted."""

    degree: int
    radicand: Fraction


def integer_root(value: int, degree: int) -> int:
    require_integer(value, "integer root radicand", 0)
    require_integer(degree, "root degree", 1, 64)
    if value < 2 or degree == 1:
        return value
    if degree == 2:
        return isqrt(value)
    low, high = 0, (1 << ((value.bit_length() + degree - 1) // degree)) + 1
    while low + 1 < high:
        mid = (low + high) // 2
        if mid**degree <= value:
            low = mid
        else:
            high = mid
    return low


def exact_root(radicand: Fraction, degree: int, max_state_bits: int) -> Fraction | None:
    require_even_inputs(radicand, 0, 0, max_state_bits)
    require_integer(degree, "root degree", 1, 64)
    check_fraction_size(
        radicand, max_state_bits, "2rev10 root seed exceeds --max-state-bits"
    )
    a = integer_root(radicand.numerator, degree)
    b = integer_root(radicand.denominator, degree)
    if a**degree == radicand.numerator and b**degree == radicand.denominator:
        return Fraction(a, b)
    return None


def _scale_product(left: int, right: int, limit: int) -> int:
    bits = left.bit_length() + right.bit_length()
    if bits - 1 > limit or (bits > limit and left > ((1 << limit) - 1) // right):
        raise BudgetExhausted("2rev10 scaled root exceeds --max-state-bits")
    return left * right


def _root_decimal_floor(
    radicand: Fraction, degree: int, exponent: int, max_state_bits: int
) -> int:
    power = degree * abs(exponent)
    if power * 3 >= max_state_bits:
        raise BudgetExhausted("2rev10 root precision exceeds --max-state-bits")
    # Bound every scale product before allocation, even near the cap.
    scale = 1
    factor = 10
    while power:
        if power & 1:
            scale = _scale_product(scale, factor, max_state_bits)
        power >>= 1
        if power:
            factor = _scale_product(factor, factor, max_state_bits)
    numerator, denominator = radicand.numerator, radicand.denominator
    target = numerator if exponent >= 0 else denominator
    target = _scale_product(target, scale, max_state_bits)
    return integer_root(
        target // denominator if exponent >= 0 else numerator // target, degree
    )


def _root_work(bit_length: int, degree: int) -> int:
    if bit_length <= 1 or degree == 1:
        return 0
    return ((bit_length + degree - 1) // degree) * degree.bit_length()


def _source_work(radicand: Fraction, degree: int, exponent: int) -> int:
    power = degree * abs(exponent)
    scale_bits = (power * 10 + 2) // 3
    scale_work = scale_bits * max(1, power.bit_length()) if power else 0
    num_bits = radicand.numerator.bit_length()
    den_bits = radicand.denominator.bit_length()
    quotient_bits = (
        max(0, num_bits + scale_bits - den_bits + 1)
        if exponent >= 0
        else max(0, num_bits - den_bits - scale_bits + 1)
    )
    return scale_work + _root_work(quotient_bits, degree)


def sqrt_even_band(
    radicand: Fraction,
    ticks: int,
    start: int,
    count: int,
    *,
    max_steps: int,
    max_state_bits: int,
    max_work: int,
    degree: int = 2,
) -> tuple[int, ...]:
    """Read a signed, left-to-right window (units 0, tenths 1) exactly."""
    require_even_inputs(radicand, ticks, max_steps, max_state_bits)
    require_integer(degree, "root degree", 1, 64)
    check_fraction_size(
        radicand, max_state_bits, "2rev10 root seed exceeds --max-state-bits"
    )
    require_integer(start, "radix window start")
    require_integer(count, "radix window count", 1, 4096)
    require_integer(max_work, "maximum radix-window work", 1)
    exact_check_work = _root_work(radicand.numerator.bit_length(), degree) + _root_work(
        radicand.denominator.bit_length(), degree
    )
    if exact_check_work > max_work:
        raise BudgetExhausted("2rev10 root seed exceeds the radix work limit")
    if exact_root(radicand, degree, max_state_bits) is not None:
        kind = "perfect-square" if degree == 2 else "perfect-power"
        raise ValueError(f"{kind} radicands must use the exact rational seed")
    pairs = ticks // 2
    width = count + 2 * pairs
    exponent = start + count + pairs - 1
    if 4 * width > max_state_bits:
        raise BudgetExhausted("2rev10 dependency window exceeds --max-state-bits")
    source_work = exact_check_work + _source_work(radicand, degree, exponent)
    if width + pairs * (count + pairs - 1) + source_work > max_work:
        raise BudgetExhausted("2rev10 dependency window exceeds the radix work limit")
    encoded = _root_decimal_floor(radicand, degree, exponent, max_state_bits)
    row = bytearray(width)
    for index in range(width - 1, -1, -1):
        encoded, row[index] = divmod(encoded, 10)
    for _ in range(pairs):
        row = bytearray(
            relative_cell_with_carry(c, b, int(a >= 5))
            for a, b, c in zip(row, row[1:], row[2:], strict=False)
        )
    return tuple(row)
