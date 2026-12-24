"""Source-authenticated finite octal cuts; never an infinite real projection."""

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import (
    RootSeed,
    exact_root,
    integer_root,
)
from number_compiler.sequences.double_reverse.rational import radix_scale, scale_product


@dataclass(frozen=True, slots=True)
class IssuedXorCut:
    """Finite source cutoff, carry boundary and two exact integer actions."""

    source_kind: str
    places: int
    source_integer: int
    first_integer: int
    second_integer: int
    widths: tuple[int, int, int]
    reflected_integers: tuple[int, int]
    products: tuple[int, int]
    forward_carry: int
    alternate_carry: int | None
    finite_scaled_value: Fraction


def bounded_power(value: int, exponent: int, cap: int) -> int:
    result, factor = 1, value
    while exponent:
        if exponent & 1:
            result = scale_product(result, factor, cap, label="xor-cut")
        exponent >>= 1
        if exponent:
            factor = scale_product(factor, factor, cap, label="xor-cut")
    return result


def _width(value: int) -> int:
    return max(1, (value.bit_length() + 2) // 3)


def reflected_cut_index(position: int, width: int) -> int:
    """Transport one finite low-order index across the authenticated cut."""
    require_integer(width, "cut width", 1, 4096)
    require_integer(position, "cut position", 0, width - 1)
    return width - 1 - position


def _root_cut(
    source: RootSeed, places: int, multiplier: int, cap: int
) -> tuple[int, int]:
    require_integer(source.degree, "root degree", 1, 64)
    if type(source.radicand) is not Fraction or source.radicand < 0:
        raise ValueError("root radicand must be a nonnegative exact fraction")
    p, q = source.radicand.numerator, source.radicand.denominator
    if max(p.bit_length(), q.bit_length()) > cap:
        raise BudgetExhausted("root source exceeds state budget")
    scale = radix_scale(8, source.degree * places, cap, label="xor-cut")
    target = scale_product(p, scale, cap, label="xor-cut")
    cut = integer_root(target // q, source.degree)
    lower = scale_product(
        bounded_power(cut, source.degree, cap), q, cap, label="xor-cut"
    )
    upper = scale_product(
        bounded_power(cut + 1, source.degree, cap), q, cap, label="xor-cut"
    )
    if not lower <= target < upper:
        raise ValueError("root cut fails exact integer bracket")
    scaled_target = scale_product(
        target, bounded_power(multiplier, source.degree, cap), cap, label="xor-cut"
    )
    carry = integer_root(scaled_target // q, source.degree) - multiplier * cut
    if not 0 <= carry < multiplier:
        raise ValueError("root source carry is outside its exact range")
    return cut, carry


def issue_xor_cut(
    source: Fraction | RootSeed,
    places: int,
    multiplier: int,
    *,
    max_steps: int,
    max_state_bits: int,
    max_work: int,
    allow_ambiguous: bool,
    integer_step: Callable[[int, int], int],
) -> IssuedXorCut:
    """Issue two integer actions on a checked finite source cutoff."""
    require_integer(places, "octal fractional places", 0, 4096)
    require_integer(max_steps, "maximum steps", 0)
    require_integer(max_state_bits, "maximum state bits", 1)
    require_integer(max_work, "maximum source-cut work", 1)
    if type(multiplier) is not int or multiplier not in (2, 3):
        raise ValueError("octal XOR multiplier must be 2 or 3")
    if type(allow_ambiguous) is not bool:
        raise TypeError("ambiguous cutoff selector must be boolean")
    if max_steps < 2:
        raise BudgetExhausted("XOR cutoff needs two steps")
    if type(source) is RootSeed:
        from number_compiler.sequences.double_reverse.radix_window import (
            estimate_root_work,
            estimate_source_work,
        )

        require_integer(source.degree, "root degree", 1, 64)
        if type(source.radicand) is not Fraction or source.radicand < 0:
            raise ValueError("root radicand must be a nonnegative exact fraction")
        source_work = (
            estimate_root_work(source.radicand.numerator.bit_length(), source.degree)
            + estimate_root_work(
                source.radicand.denominator.bit_length(), source.degree
            )
            + 2 * estimate_source_work(source.radicand, source.degree, places, 8)
            + estimate_source_work(source.radicand, source.degree, 0, 8)
            + 2
            * (source.radicand.numerator.bit_length() + 4 * source.degree * places + 16)
        )
        if source_work > max_work:
            raise BudgetExhausted("root cutoff exceeds work budget")
        root = exact_root(
            source.radicand, source.degree, max_state_bits, label="xor-cut"
        )
        if root is not None:
            source = root
    if type(source) is Fraction:
        estimated_work = 4 * places * max(1, places.bit_length()) + 3 * (
            source.numerator.bit_length()
            + source.denominator.bit_length()
            + 4 * places
            + 1
        )
        if estimated_work > max_work:
            raise BudgetExhausted("rational cutoff exceeds work budget")
    marker = radix_scale(8, places, max_state_bits, label="xor-cut")
    alternate: int | None = None
    if type(source) is Fraction:
        if source < 0:
            raise ValueError("XOR source must be nonnegative")
        if (
            max(source.numerator.bit_length(), source.denominator.bit_length())
            > max_state_bits
        ):
            raise BudgetExhausted("exact source exceeds state budget")
        target = scale_product(
            source.numerator, marker, max_state_bits, label="xor-cut"
        )
        cut, remainder = divmod(target, source.denominator)
        carry, fraction = divmod(multiplier * remainder, source.denominator)
        if fraction == 0 and carry > 0:
            alternate = carry - 1
        integer_part = source.numerator // source.denominator
        source_kind = "rational"
    elif type(source) is RootSeed:
        cut, carry = _root_cut(source, places, multiplier, max_state_bits)
        integer_part, _ = _root_cut(source, 0, multiplier, max_state_bits)
        source_kind = "irrational_root"
    else:
        raise TypeError("XOR cutoff requires an exact fraction or RootSeed")
    if alternate is not None and not allow_ambiguous:
        raise ValueError(
            "ambiguous source-tail carry requires explicit finite-side admission"
        )
    whole_width = 0 if integer_part == 0 else _width(integer_part)
    expected_width = whole_width + places
    source_is_zero = (
        source == 0 if isinstance(source, Fraction) else source.radicand == 0
    )
    if cut == 0 and not source_is_zero:
        raise ValueError("finite cutoff has an unsupported leading-zero anchor")
    if expected_width == 0 and cut == 0:
        expected_width = 1
    if (cut == 0 and expected_width != 1) or _width(cut) != expected_width:
        raise ValueError("finite cutoff has an unsupported leading-zero anchor")
    value = cut
    widths = [_width(value)]
    values: list[int] = []
    reflected: list[int] = []
    products: list[int] = []
    for _ in range(2):
        width = _width(value)
        remaining, reverse = value, 0
        for _ in range(width):
            remaining, digit = divmod(remaining, 8)
            reverse = scale_product(reverse, 8, max_state_bits, label="xor-cut") + digit
        product = scale_product(multiplier, reverse, max_state_bits, label="xor-cut")
        reflected.append(reverse)
        products.append(product)
        expected = value ^ product
        if expected.bit_length() > max_state_bits:
            raise BudgetExhausted("XOR cutoff output exceeds state budget")
        actual = integer_step(value, multiplier)
        if type(actual) is not int or actual != expected:
            raise ValueError("integer XOR owner differs from source-issued cutoff")
        value = actual
        values.append(value)
        widths.append(_width(value))
    return IssuedXorCut(
        source_kind,
        places,
        cut,
        values[0],
        values[1],
        (widths[0], widths[1], widths[2]),
        (reflected[0], reflected[1]),
        (products[0], products[1]),
        carry,
        alternate,
        Fraction(value, marker),
    )
