"""Exact bounded radix floors for shared certified irrational sources."""

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
from os import environ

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


def _signed_binary_plan(
    source: Fraction | AffineRoot,
    coefficient: int,
    offset: int,
    start: int,
    count: int,
    max_state_bits: int,
    max_work: int,
    quadratic_radicand: bool,
) -> tuple[int, int]:
    """Validate and precharge the exact source guard and bounded readout."""
    require_integer(coefficient, "affine coefficient")
    require_integer(offset, "affine offset")
    require_integer(start, "binary band start")
    require_integer(count, "binary band count", 1, 4096)
    require_integer(max_state_bits, "maximum state bits", 1)
    require_integer(max_work, "maximum affine work", 1)
    if type(quadratic_radicand) is not bool:
        raise TypeError("quadratic_radicand must be a boolean")
    if (coefficient, offset) not in ((1, 0), (-1, 4), (3, 0), (2, -1), (5, -3)):
        raise ValueError("unsupported signed affine binary action")
    if type(source) not in (Fraction, AffineRoot):
        raise TypeError("binary source must be an exact fraction or affine root")
    if quadratic_radicand and type(source) is not Fraction:
        raise TypeError("quadratic radicand must be an exact fraction")
    places = max(0, start + count - 1)
    if (
        max(abs(start).bit_length(), abs(start + count - 1).bit_length())
        > max_state_bits
    ):
        raise BudgetExhausted("binary band coordinate exceeds --max-state-bits")
    if isinstance(source, Fraction):
        numerator, denominator = source.numerator, source.denominator
        components = max(abs(numerator).bit_length(), denominator.bit_length())
    else:
        components = source_bits(source)
    # This bound covers all products used by the squared guard and by the
    # scaled exact root, including the signed coefficient and offset.
    needed = 3 * components + 2 * places + 12
    if needed > max_state_bits:
        raise BudgetExhausted("binary source exceeds --max-state-bits")
    work = 16 * needed + 4 * count + 32
    if work > max_work:
        raise BudgetExhausted("binary source exceeds the work limit")
    if isinstance(source, Fraction):
        upper = 4 if quadratic_radicand else 2
        if not source.denominator < source.numerator < upper * source.denominator:
            raise ValueError("binary source must satisfy 1 < x < 2")
    else:
        # For a nonsquare c, both inequalities are strict. Test them by
        # squaring only nonnegative integer quantities; no float or root call.
        low = source.d - source.a
        high = 2 * source.d - source.a
        square = source.b * source.b * source.c
        if high <= 0 or (low >= 0 and square <= low * low) or square >= high * high:
            raise ValueError("binary source must satisfy 1 < x < 2")
    return places, work


def resolve_marked_binary_third(
    source: Fraction | AffineRoot,
    start: int,
    count: int,
    *,
    max_state_bits: int,
    max_work: int,
    quadratic_radicand: bool = False,
) -> tuple[int, int, int]:
    """Authenticate a binary source, then select and preflight its third phase.

    The returned coefficient, offset and binary shift represent either 3*x
    or (5*x-3)/2.  At equality x=3/2 the high branch is selected.  Both
    source and resulting output plans obey the same state and work limits.
    """
    coefficient, offset, shift, _ = bind_signed_affine_binary(
        source,
        None,
        start,
        count,
        max_state_bits=max_state_bits,
        max_work=max_work,
        quadratic_radicand=quadratic_radicand,
    )
    return coefficient, offset, shift


def _third_phase(
    source: Fraction | AffineRoot, quadratic_radicand: bool
) -> tuple[int, int, int]:
    if isinstance(source, Fraction):
        high = (
            4 * source.numerator >= 9 * source.denominator
            if quadratic_radicand
            else 2 * source.numerator >= 3 * source.denominator
        )
    else:
        assert isinstance(source, AffineRoot)
        boundary = 3 * source.d - 2 * source.a
        high = (
            boundary <= 0 or 4 * source.b * source.b * source.c >= boundary * boundary
        )
    return (3, 0, 0) if high else (5, -3, -1)


def bind_signed_affine_binary(
    source: Fraction | AffineRoot,
    action: tuple[int, int] | None,
    start: int,
    count: int,
    *,
    max_state_bits: int,
    max_work: int,
    quadratic_radicand: bool = False,
) -> tuple[int, int, int, Callable[[], tuple[int, ...]]]:
    """Bind a checked fixed action, or select the third phase after admission.

    The state and work bounds cover every supported coefficient. The low
    third phase shifts left by one coordinate, so the scale can only shrink.
    The lower coordinate can grow in magnitude and needs its own check.
    """
    coefficient, offset = (1, 0) if action is None else action
    places, _ = _signed_binary_plan(
        source,
        coefficient,
        offset,
        start,
        count,
        max_state_bits,
        max_work,
        quadratic_radicand,
    )
    shift = 0
    if action is None:
        coefficient, offset, shift = _third_phase(source, quadratic_radicand)
        if shift:
            start += shift
            if abs(start).bit_length() > max_state_bits:
                raise BudgetExhausted("binary band coordinate exceeds --max-state-bits")
            places = max(0, places + shift)

    def read() -> tuple[int, ...]:
        return _read_binary_band(
            source,
            coefficient,
            offset,
            start,
            count,
            places,
            max_state_bits,
            quadratic_radicand,
        )

    return coefficient, offset, shift, read


def validate_signed_affine_binary(
    source: Fraction | AffineRoot,
    coefficient: int,
    offset: int,
    start: int,
    count: int,
    *,
    max_state_bits: int,
    max_work: int,
    quadratic_radicand: bool = False,
) -> None:
    """Preflight the same source, guard, state and work as the band reader."""
    _signed_binary_plan(
        source,
        coefficient,
        offset,
        start,
        count,
        max_state_bits,
        max_work,
        quadratic_radicand,
    )


def signed_affine_binary_band(
    source: Fraction | AffineRoot,
    coefficient: int,
    offset: int,
    start: int,
    count: int,
    *,
    max_state_bits: int,
    max_work: int,
    quadratic_radicand: bool = False,
) -> tuple[int, ...]:
    """Read units-first coordinates of an exact signed affine binary value.

    Position zero is the units bit, positive positions are fractional, and
    negative positions address higher integer bits. A quadratic RootSeed is
    passed as its rational radicand with ``quadratic_radicand=True``.
    """
    _, _, _, read = bind_signed_affine_binary(
        source,
        (coefficient, offset),
        start,
        count,
        max_state_bits=max_state_bits,
        max_work=max_work,
        quadratic_radicand=quadratic_radicand,
    )
    return read()


def _read_binary_band(
    source: Fraction | AffineRoot,
    coefficient: int,
    offset: int,
    start: int,
    count: int,
    places: int,
    max_state_bits: int,
    quadratic_radicand: bool,
) -> tuple[int, ...]:
    if environ.get("NUMBER_COMPILER_EXPERIMENTAL_SIGNED_BINARY_NATIVE") == "1":
        from number_compiler.arithmetic.fields.signed_affine_binary_native import (
            try_signed_affine_binary,
        )

        native = try_signed_affine_binary(
            source,
            coefficient,
            offset,
            start,
            count,
            places,
            quadratic_radicand=quadratic_radicand,
        )
        if native is not None:
            return native
    scale = radix_scale(2, places, max_state_bits, label="binary-source")
    magnitude = scale_product(
        abs(coefficient), scale, max_state_bits, label="binary-source"
    )
    exact = False
    if isinstance(source, Fraction):
        if quadratic_radicand:
            square = scale_product(
                magnitude, magnitude, max_state_bits, label="binary-source"
            )
            numerator = scale_product(
                source.numerator, square, max_state_bits, label="binary-source"
            )
            floor = isqrt(numerator // source.denominator)
            exact = floor * floor * source.denominator == numerator
        else:
            numerator = scale_product(
                source.numerator, magnitude, max_state_bits, label="binary-source"
            )
            floor, remainder = divmod(numerator, source.denominator)
            exact = remainder == 0
    else:
        assert type(source) is AffineRoot
        floor = _affine_floor(source, magnitude, max_state_bits, lambda _units: None)
    signed = floor if coefficient > 0 else -floor - int(not exact)
    value = signed + offset * scale
    if value < 0 or value.bit_length() > max_state_bits:
        raise BudgetExhausted("binary affine result exceeds --max-state-bits")
    return tuple(
        (value >> (places - position)) & 1 for position in range(start, start + count)
    )
