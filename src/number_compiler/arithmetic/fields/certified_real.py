"""Exact bounded radix floors for shared certified irrational sources."""

from collections.abc import Callable
from dataclasses import dataclass
from math import isqrt

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.certified_pi import PiOffset, pi_scaled_floor
from number_compiler.arithmetic.fields.radix_scale import radix_scale, scale_product
from number_compiler.resources.budget_exhausted import BudgetExhausted


@dataclass(frozen=True, slots=True)
class AffineRoot:
    """The exact irrational nonnegative real ``(a + b*sqrt(c)) / d``.

    Callers parsing untrusted integers must apply their input bit bound before
    construction: checking that ``c`` is nonsquare requires an integer root.
    """

    a: int
    b: int
    c: int
    d: int

    def __post_init__(self) -> None:
        require_integer(self.a, "root offset numerator", 0)
        require_integer(self.b, "root coefficient", 1)
        require_integer(self.c, "root radicand", 1)
        require_integer(self.d, "root denominator", 1)
        root = isqrt(self.c)
        if root * root == self.c:
            raise ValueError("square radicands must use an exact rational source")


@dataclass(frozen=True, slots=True)
class EOffset:
    """The exact real ``offset + e`` for a nonnegative integer offset."""

    offset: int = 0

    def __post_init__(self) -> None:
        require_integer(self.offset, "e integer offset", 0)


CertifiedReal = PiOffset | AffineRoot | EOffset


def golden_ratio() -> AffineRoot:
    """Return the exact source (1 + sqrt(5))/2."""
    return AffineRoot(1, 1, 5, 2)


def source_bits(source: CertifiedReal) -> int:
    """Return the largest exact source-component bit width, before scaling."""
    if type(source) is PiOffset or type(source) is EOffset:
        return max(1, source.offset.bit_length())
    if type(source) is AffineRoot:
        return max(
            value.bit_length() for value in (source.a, source.b, source.c, source.d)
        )
    raise TypeError("source must be a certified real")


def whole_bound(source: CertifiedReal) -> int:
    """Return an integer strictly greater than the nonnegative source."""
    if type(source) is PiOffset:
        return source.offset + 4
    if type(source) is EOffset:
        return source.offset + 3
    if type(source) is AffineRoot:
        upper_numerator = source.a + source.b * (isqrt(source.c) + 1)
        return (upper_numerator + source.d - 1) // source.d
    raise TypeError("source must be a certified real")


def _bounded_sum(left: int, right: int, limit: int) -> int:
    value = left + right
    if value.bit_length() > limit:
        raise BudgetExhausted("real-source sum exceeds --max-state-bits")
    return value


def _affine_floor(
    source: AffineRoot, scale: int, bits: int, charge: Callable[[int], None]
) -> int:
    charge(source_bits(source) + 4 * scale.bit_length() + 1)
    scaled_a = scale_product(source.a, scale, bits, label="real-source")
    scaled_b = scale_product(source.b, scale, bits, label="real-source")
    square = scale_product(scaled_b, scaled_b, bits, label="real-source")
    radicand = scale_product(source.c, square, bits, label="real-source")
    # Integer division permits flooring the irrational numerator first.
    return _bounded_sum(scaled_a, isqrt(radicand), bits) // source.d


def _e_floor(
    source: EOffset, scale: int, bits: int, charge: Callable[[int], None]
) -> int:
    charge(source.offset.bit_length() + scale.bit_length() + 1)
    anchor = scale_product(source.offset, scale, bits, label="real-source")
    # At n >= 1, A/n! = sum_{k=0}^n 1/k!, and the positive tail is
    # strictly less than 1/(n*n!). Both endpoints are rational integers.
    n, factorial, partial = 1, 1, 2
    while True:
        charge(
            scale.bit_length()
            + partial.bit_length()
            + factorial.bit_length()
            + n.bit_length()
        )
        numerator = scale_product(scale, partial, bits, label="real-source")
        lower, remainder = divmod(numerator, factorial)
        tail_numerator = scale_product(n, remainder, bits, label="real-source")
        tail_numerator = _bounded_sum(tail_numerator, scale, bits)
        tail_denominator = scale_product(n, factorial, bits, label="real-source")
        upper = lower + tail_numerator // tail_denominator
        if lower == upper:
            return _bounded_sum(anchor, lower, bits)
        n += 1
        factorial = scale_product(factorial, n, bits, label="real-source")
        partial = _bounded_sum(
            scale_product(partial, n, bits, label="real-source"), 1, bits
        )


def certified_scaled_floor(
    source: CertifiedReal,
    digits: int,
    max_state_bits: int,
    charge: Callable[[int], None],
    *,
    radix: int = 8,
) -> int:
    """Return the certified floor of ``source * radix**digits`` or refuse."""
    require_integer(radix, "source radix", 2, 36)
    require_integer(digits, "source digits", 0, 4096)
    require_integer(max_state_bits, "maximum state bits", 1)
    if source_bits(source) > max_state_bits:
        raise BudgetExhausted("real source exceeds --max-state-bits")
    if type(source) is PiOffset:
        return pi_scaled_floor(source, digits, max_state_bits, charge, radix=radix)
    charge((radix - 1).bit_length() * digits + source_bits(source) + 1)
    scale = radix_scale(radix, digits, max_state_bits, label="real-source")
    if type(source) is AffineRoot:
        return _affine_floor(source, scale, max_state_bits, charge)
    if type(source) is EOffset:
        return _e_floor(source, scale, max_state_bits, charge)
    raise TypeError("source must be a certified real")
