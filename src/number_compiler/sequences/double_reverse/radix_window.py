"""Exact open-tail windows for the original two-tick decimal carry rule."""

from collections.abc import Generator
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.certified_floor_cache import PiFloorCheck
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.arithmetic.fields.certified_real import (
    AffineRoot,
    CertifiedReal,
    EOffset,
    certified_scaled_floor,
    source_bits,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.parent_relative_rails import (
    relative_cell_with_carry,
)
from number_compiler.sequences.double_reverse.rational import (
    check_fraction_size,
    decimal_scale,
    radix_scale,
    require_even_inputs,
    require_radix_domain,
    require_radix_inputs,
    require_radix_tick,
    scale_product,
)


@dataclass(frozen=True, slots=True)
class RootSeed:
    """An exact algebraic root; no floating-point approximation is accepted."""

    degree: int
    radicand: Fraction


def native_window_work(
    encoded: int,
    radix: int,
    multiplier: int,
    width: int,
    pairs: int,
    available: int,
    byteorder: str,
) -> int | None:
    """Preflight the native ABI on a certified nonnegative source floor.

    The source may have a nonzero quotient above the requested window; the
    independent checker binds that quotient as well as the emitted digits.
    """
    if (
        any(
            type(value) is not int
            for value in (encoded, radix, multiplier, width, pairs, available)
        )
        or encoded < 0
        or encoded.bit_length() > 192
        or byteorder != "little"
        or not 4 <= radix <= 16
        or radix % 2
        or not 2 <= multiplier <= radix
        or radix % multiplier
        or not 3 <= width <= 4098
        or not 1 <= pairs <= (width - 1) // 2
        or available < 0
    ):
        return None
    work = 8 * (width + (pairs - 1) * (width - pairs))
    return work if work <= available else None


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


_ROOT_CHECK: ContextVar[list[tuple[object, ...]] | None] = ContextVar(
    "radix_window_root_check", default=None
)


@contextmanager
def root_check_scope() -> Generator[None, None, None]:
    """Retain one successful exact-root check only during this query."""
    token = _ROOT_CHECK.set([])
    try:
        yield
    finally:
        _ROOT_CHECK.reset(token)


def exact_root(
    radicand: Fraction, degree: int, max_state_bits: int, *, label: str = "2rev10"
) -> Fraction | None:
    if label == "2rev10":
        require_even_inputs(radicand, 0, 0, max_state_bits)
    else:
        require_radix_inputs(radicand, 0, 0, max_state_bits)
    require_integer(degree, "root degree", 1, 64)
    check_fraction_size(
        radicand, max_state_bits, f"{label} root seed exceeds --max-state-bits"
    )
    key = (radicand, degree, max_state_bits, label, integer_root, isqrt)
    cache = _ROOT_CHECK.get()
    if cache and cache[0][0] == key:
        result = cache[0][1]
        assert result is None or isinstance(result, Fraction)
        return result
    a = integer_root(radicand.numerator, degree)
    b = integer_root(radicand.denominator, degree)
    result = (
        Fraction(a, b)
        if a**degree == radicand.numerator and b**degree == radicand.denominator
        else None
    )
    if cache is not None:
        cache[:] = [(key, result, a)]
    return result


def _root_decimal_floor(
    radicand: Fraction,
    degree: int,
    exponent: int,
    max_state_bits: int,
    radix: int = 10,
    label: str = "2rev10",
) -> int:
    power = degree * abs(exponent)
    scale = (
        decimal_scale(power, max_state_bits)
        if radix == 10 and label == "2rev10"
        else radix_scale(radix, power, max_state_bits)
    )
    numerator, denominator = radicand.numerator, radicand.denominator
    target = numerator if exponent >= 0 else denominator
    target = scale_product(target, scale, max_state_bits, label=label)
    # A successful query-local root check already computed floor(root(n)).
    # For an integer radicand, floor(root(n) / radix**k) is exactly
    # floor(root(n)) // radix**k. Keep the scale checks above unchanged.
    cache = _ROOT_CHECK.get()
    key = (radicand, degree, max_state_bits, label, integer_root, isqrt)
    if denominator == 1 and exponent <= 0 and cache and cache[0][0] == key:
        source_root = cache[0][2]
        assert type(source_root) is int
        places = -exponent
        if places >= source_root.bit_length():
            return 0
        return source_root // radix_scale(radix, places, max_state_bits)
    return integer_root(
        target // denominator if exponent >= 0 else numerator // target, degree
    )


def estimate_root_work(bit_length: int, degree: int) -> int:
    if bit_length <= 1 or degree == 1:
        return 0
    return ((bit_length + degree - 1) // degree) * degree.bit_length()


def estimate_source_work(
    radicand: Fraction, degree: int, exponent: int, radix: int = 10
) -> int:
    power = degree * abs(exponent)
    scale_bits = (power * 10 + 2) // 3 if radix == 10 else power * radix.bit_length()
    scale_work = scale_bits * max(1, power.bit_length()) if power else 0
    num_bits = radicand.numerator.bit_length()
    den_bits = radicand.denominator.bit_length()
    quotient_bits = (
        max(0, num_bits + scale_bits - den_bits + 1)
        if exponent >= 0
        else max(0, num_bits - den_bits - scale_bits + 1)
        if radix == 10
        else max(0, num_bits - den_bits + 1)
    )
    return scale_work + estimate_root_work(quotient_bits, degree)


def root_even_band(
    radicand: Fraction | CertifiedReal,
    ticks: int,
    start: int,
    count: int,
    *,
    max_steps: int,
    max_state_bits: int,
    max_work: int,
    degree: int = 2,
    radix: int = 10,
    multiplier: int = 2,
) -> tuple[int, ...]:
    """Read a signed, left-to-right window (units 0, tenths 1) exactly."""
    require_radix_domain(radix, multiplier)
    label = f"{multiplier}rev{radix}"
    if isinstance(radicand, Fraction):
        if label == "2rev10":
            require_even_inputs(radicand, ticks, max_steps, max_state_bits)
        else:
            require_radix_inputs(radicand, ticks, max_steps, max_state_bits)
        require_integer(degree, "root degree", 1, 64)
        check_fraction_size(
            radicand, max_state_bits, f"{label} root seed exceeds --max-state-bits"
        )
    else:
        require_radix_tick(ticks, max_steps, max_state_bits, decimal=label == "2rev10")
        try:
            bits = source_bits(radicand)
        except TypeError as error:
            raise ValueError(
                "radix window requires an exact Fraction or certified real"
            ) from error
        if bits > max_state_bits:
            raise BudgetExhausted(f"{label} real source exceeds --max-state-bits")
    require_integer(start, "radix window start")
    require_integer(count, "radix window count", 1, 4096)
    require_integer(max_work, "maximum radix-window work", 1)
    exact_check_work = 0
    if isinstance(radicand, Fraction):
        exact_check_work = estimate_root_work(
            radicand.numerator.bit_length(), degree
        ) + estimate_root_work(radicand.denominator.bit_length(), degree)
        if exact_check_work > max_work:
            raise BudgetExhausted(f"{label} root seed exceeds the radix work limit")
        if exact_root(radicand, degree, max_state_bits, label=label) is not None:
            kind = "perfect-square" if degree == 2 else "perfect-power"
            raise ValueError(f"{kind} radicands must use the exact rational seed")
    pairs = ticks // 2
    width = count + 2 * pairs
    exponent = start + count + pairs - 1
    if radix.bit_length() * width > max_state_bits:
        raise BudgetExhausted(f"{label} dependency window exceeds --max-state-bits")
    spent = width + pairs * (count + pairs - 1)
    if spent > max_work:
        raise BudgetExhausted(f"{label} dependency window exceeds the radix work limit")
    source_cost = 0

    def reserve_certificate(work: int) -> bool:
        nonlocal spent
        if work > max_work - spent:
            return False
        spent += work
        return True

    if isinstance(radicand, CertifiedReal):

        def charge(units: int) -> None:
            nonlocal spent
            if units > max_work - spent:
                raise BudgetExhausted(
                    f"{label} real source exceeds the radix work limit"
                )
            spent += units

        source_before = spent
        if type(radicand) is PiOffset:
            encoded = PiFloorCheck(radicand, max_state_bits, radix=radix).read(
                radicand, max(0, exponent), max_state_bits, charge, radix=radix
            )
        else:
            encoded = certified_scaled_floor(
                radicand, max(0, exponent), max_state_bits, charge, radix=radix
            )
        source_cost = spent - source_before
        if exponent < 0:
            power = -exponent
            if power >= encoded.bit_length():
                encoded = 0
            else:
                charge(power * radix.bit_length() * max(1, power.bit_length()))
                encoded //= radix_scale(radix, power, max_state_bits)
    else:
        source_work = exact_check_work + estimate_source_work(
            radicand, degree, exponent, radix
        )
        if spent + source_work > max_work:
            raise BudgetExhausted(
                f"{label} dependency window exceeds the radix work limit"
            )
        encoded = _root_decimal_floor(
            radicand, degree, exponent, max_state_bits, radix, label
        )
        spent += source_work
    if pairs >= 1 and encoded.bit_length() <= 192:
        import os
        import sys

        if (
            os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW") == "1"
            and (
                native_work := native_window_work(
                    encoded,
                    radix,
                    multiplier,
                    width,
                    pairs,
                    max_work - spent,
                    sys.byteorder,
                )
            )
            is not None
        ):
            packed_check = False
            packed_work = 0
            if (radix, multiplier) == (10, 2) and pairs > 1:
                from number_compiler.sequences.double_reverse.open_h_pair import (
                    packed_window_work,
                )

                proposed_work = packed_window_work(width, pairs)
                source_recheck = (
                    source_cost if isinstance(radicand, CertifiedReal) else 0
                )
                if (
                    4 * width + 4 <= max_state_bits
                    and proposed_work <= max_work - spent - native_work - source_recheck
                ):
                    packed_check = True
                    packed_work = proposed_work
            # The scalar checker owns small rows; this is only a performance
            # admission for an already optional native proposal.
            elif (
                (radix, multiplier) != (10, 2)
                and 2 <= multiplier <= 5
                and radix <= 14
                and multiplier * radix - 1 < 128
                and pairs * (width - pairs - 1) >= pairs * (8 + 4 * (multiplier - 1))
            ):
                from number_compiler.sequences.double_reverse.packed_radix_window import (
                    packed_radix_work,
                )

                proposed_work = packed_radix_work(width, pairs, multiplier)
                source_recheck = (
                    source_cost if isinstance(radicand, CertifiedReal) else 0
                )
                if (
                    8 * width + 1 <= max_state_bits
                    and proposed_work <= max_work - spent - native_work - source_recheck
                ):
                    packed_check = True
                    packed_work = proposed_work
            if type(radicand) is PiOffset:
                if (
                    0 <= exponent <= 32
                    and radicand.offset <= 4095
                    and source_cost + native_work <= max_work - spent
                ):
                    from number_compiler.sequences.double_reverse.open_h_pair import (
                        checked_pi_radix_window,
                        resolve_pi_radix_window,
                    )

                    pi_action = resolve_pi_radix_window()
                    if pi_action is not None:
                        spent += source_cost + native_work + packed_work
                        result = checked_pi_radix_window(
                            radicand.offset,
                            radix,
                            exponent,
                            multiplier,
                            width,
                            encoded,
                            source_cost,
                            pi_action,
                            pairs,
                            packed_check=packed_check,
                            reserve_certificate=reserve_certificate,
                        )
                        if result is not None:
                            return result
            else:
                descriptor: tuple[int, int, int, int] | None = None
                if 0 <= exponent <= 32:
                    if type(radicand) is EOffset and radicand.offset <= 4095:
                        descriptor = (0, radicand.offset, 0, 1)
                    elif (
                        type(radicand) is AffineRoot
                        and radicand.b == 1
                        and radicand.a <= 15
                        and radicand.c <= 255
                        and radicand.d <= 15
                    ):
                        descriptor = (1, radicand.a, radicand.c, radicand.d)
                action = None
                if descriptor is not None:
                    from number_compiler.sequences.double_reverse.open_h_pair import (
                        checked_real_radix_window,
                        real_source_work_bound,
                        resolve_real_or_checked_window,
                    )

                    extra_work = real_source_work_bound(descriptor[0], radix, exponent)
                    available = max_work - spent - source_cost - native_work
                    if packed_work > available - extra_work:
                        packed_check = False
                        packed_work = 0
                    real_action, action = resolve_real_or_checked_window(
                        allow_real=extra_work <= available
                    )
                    if real_action is not None:
                        spent += source_cost + native_work + packed_work + extra_work
                        result = checked_real_radix_window(
                            *descriptor,
                            radix,
                            exponent,
                            multiplier,
                            width,
                            encoded,
                            source_cost,
                            real_action,
                            pairs,
                            packed_check=packed_check,
                            reserve_certificate=reserve_certificate,
                        )
                        if result is not None:
                            return result
                from number_compiler.sequences.double_reverse.open_h_pair import (
                    checked_radix_window,
                    resolve_checked_radix_window,
                )

                if descriptor is None:
                    action = resolve_checked_radix_window()
                if action is not None:
                    spent += native_work + packed_work
                    result = checked_radix_window(
                        encoded,
                        radix,
                        multiplier,
                        width,
                        action,
                        pairs,
                        packed_check=packed_check,
                        reserve_certificate=reserve_certificate,
                    )
                    if result is not None:
                        return result
    # The already-certified finite halo is all zero. Every admitted open H
    # pair maps three zero digits to zero, so its entire demanded interior
    # stays zero. Preserve the separately opted-in one-pair proposal as well.
    if encoded == 0:
        if pairs != 1:
            return (0,) * count
        import os

        if os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H") != "1":
            return (0,) * count
    row = bytearray(width)
    for index in range(width - 1, -1, -1):
        encoded, row[index] = divmod(encoded, radix)
    # This is a single ordered pair on an already budgeted finite halo. It
    # makes no assertion about the open source outside the supplied window.
    if pairs == 1:
        import os

        if os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H") == "1":
            from number_compiler.sequences.double_reverse.open_h_pair import (
                try_open_h_pair,
            )

            native_row = try_open_h_pair(row, radix, multiplier)
            if native_row is not None:
                return tuple(native_row)
    response = (
        None
        if (radix, multiplier) == (10, 2)
        else OrderedRadixResponse(radix, multiplier)
    )
    if response is None:
        for _ in range(pairs):
            row = bytearray(
                relative_cell_with_carry(c, b, int(a >= 5))
                for a, b, c in zip(row, row[1:], row[2:], strict=False)
            )
    elif pairs == 1:
        row = response.open_window(row)
    elif pairs:
        row = response.open_window_steps(
            row, pairs, max_work=pairs * (width - pairs - 1)
        )
    return tuple(row)
