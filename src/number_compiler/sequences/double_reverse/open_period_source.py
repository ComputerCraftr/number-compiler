"""One-crossing proposal for a bounded, source-checked open rational period."""

from collections.abc import Callable
from fractions import Fraction
from functools import lru_cache
from math import gcd
from types import ModuleType
from typing import cast

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.arithmetic.fields.radix_scale import radix_scale
from number_compiler.kernels import reflected_multiply_module

_ALPHABET = b"0123456789abcdef"
_ASCII = bytes.maketrans(bytes(range(16)), _ALPHABET)
_OpenPeriodAction = Callable[[int, int, int, int, int], object]


@lru_cache(maxsize=1)
def _source_backend(
    loader: Callable[[], ModuleType | None],
) -> _OpenPeriodAction | None:
    candidate: object = getattr(loader(), "open_period_source", None)
    return cast(_OpenPeriodAction, candidate) if callable(candidate) else None


def clear_open_period_source_backend() -> None:
    """Refresh this optional capability after installing an extension in-process."""
    _source_backend.cache_clear()


def _proper_divisors(period: int) -> tuple[int, ...]:
    """Return the maximal proper divisors needed to certify a first return."""
    rest = period
    prime = 2
    result: list[int] = []
    while prime * prime <= rest:
        if rest % prime == 0:
            result.append(period // prime)
            while rest % prime == 0:
                rest //= prime
        prime += 1
    if rest > 1:
        result.append(period // rest)
    return tuple(result)


def try_open_period_source(
    value: Fraction,
    radix: int,
    multiplier: int,
    max_bits: int,
    checked_field: Callable[
        [Fraction, int, int, int, int, int], tuple[int, int] | None
    ],
) -> Fraction | None:
    """Check a native source and H proposal against the exact rational field.

    The caller owns normal input validation and fallback. This restricted
    proper-fraction, zero-preperiod path does not certify later pairs.
    """
    if (
        (radix, multiplier) not in ((6, 2), (6, 3), (10, 5), (14, 2))
        or not 0 < value.numerator < value.denominator
        or not 257 <= value.denominator < 1 << 56
        or gcd(value.denominator, radix) != 1
    ):
        return None
    limit = min(512, max_bits // radix.bit_length())
    if limit < 128:
        return None
    kernel = _source_backend(reflected_multiply_module)
    if kernel is None:
        return None
    proposal: object = kernel(
        value.numerator, value.denominator, radix, multiplier, limit
    )
    if proposal is None:
        return None
    if type(proposal) is not tuple:
        raise ValueError("invalid open period source proposal")
    fields = cast(tuple[object, ...], proposal)
    if len(fields) != 2:
        raise ValueError("invalid open period source proposal")
    source, output = fields
    if (
        type(source) is not bytes
        or type(output) is not bytes
        or not 128 <= len(source) <= limit
        or len(output) != len(source) + 1
        or max(source) >= radix
        or max(output) >= radix
    ):
        raise ValueError("invalid open period source proposal")
    period = len(source)
    cycle = radix_scale(radix, period, max_bits) - 1
    word = int(source.translate(_ASCII), radix)
    if word * value.denominator != value.numerator * cycle or any(
        pow(radix, proper, value.denominator) == 1
        for proper in _proper_divisors(period)
    ):
        raise ValueError("open period source or first return mismatch")
    ordered = OrderedRadixResponse(radix, multiplier)
    carry_ascii = bytes.maketrans(
        bytes(range(16)),
        bytes(
            _ALPHABET[ordered.carries[digit] if digit < radix else 0]
            for digit in range(16)
        ),
    )
    carry_num = int(source.translate(carry_ascii), radix)
    ratio = checked_field(value, radix, multiplier, carry_num, cycle, max_bits)
    if ratio is None:
        return None
    numerator, denominator = ratio
    if cycle.bit_length() + radix.bit_length() - 1 > max_bits:
        return None
    output_scale = cycle * radix
    if output_scale.bit_length() > max_bits:
        return None
    before = output[0]
    following = int(output[1:].translate(_ASCII), radix)
    response = before * cycle + following
    if response >= output_scale:
        return None
    if response * denominator != (numerator % denominator) * output_scale:
        raise ValueError("open period response differs from checked rational pair")
    return Fraction(numerator, denominator)
