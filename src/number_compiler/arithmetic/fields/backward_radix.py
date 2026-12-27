"""Source-checked backward radix windows for reduced periodic fractions."""

from __future__ import annotations

import os
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from typing import cast

from number_compiler.arithmetic.contracts.input_validation import require_integer


def backward_radix_action() -> object:
    """Find the optional shared issuer for an admitted request."""
    from number_compiler.kernels import reverse_quotients_module

    return getattr(reverse_quotients_module(), "backward_radix_band", None)


@dataclass(frozen=True, slots=True)
class BackwardRadixBand:
    """One checked, source-bound backward band in chronological order."""

    source: Fraction
    radix: int
    start: int
    digits: tuple[int, ...]
    initial_remainder: int
    final_remainder: int
    euclid_steps: int
    power_products: int
    digit_steps: int


def backward_radix_work_bound(count: int, start: int, denominator: int) -> int:
    """Bound the native proposal and independent ordered-source check."""
    count = require_integer(count, "backward radix count", 0)
    start = require_integer(start, "backward radix start", 0)
    denominator = require_integer(denominator, "backward radix denominator", 2)
    return 12 * count + 6 * start.bit_length() + 8 * denominator.bit_length() + 16


def checked_backward_band(
    source: Fraction,
    radix: int,
    start: int,
    count: int,
    *,
    max_work: int,
) -> BackwardRadixBand | None:
    """Try a bounded native proposal, then check its exact source and seams.

    The first digit precedes ``start``; subsequent digits move further back.
    Unsupported fractions, missing native code and unfunded speculation
    decline so that the caller keeps its existing source and budget policy.
    """
    if type(source) is not Fraction:
        raise TypeError("backward radix source must be an exact fraction")
    radix = require_integer(radix, "backward radix", 2)
    start = require_integer(start, "backward radix start", 0)
    count = require_integer(count, "backward radix count", 0)
    max_work = require_integer(max_work, "backward radix work", 0)
    numerator, denominator = source.numerator, source.denominator
    if (
        not 0 < numerator < denominator <= 2**31 - 1
        or radix > 36
        or count > 4096
        or start > 2**63 - 1
        or gcd(numerator, denominator) != 1
        or gcd(radix, denominator) != 1
        or backward_radix_work_bound(count, start, denominator) > max_work
        or os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX") != "1"
    ):
        return None
    action = backward_radix_action()
    if not callable(action):
        return None
    packet: object = action(numerator, denominator, radix, start, count)
    if packet is None:
        return None
    if type(packet) is not tuple:
        raise ValueError("invalid backward radix response")
    fields = cast(tuple[object, ...], packet)
    if len(fields) != 7:
        raise ValueError("invalid backward radix response")
    digits, initial, final, inverse, euclid_steps, products, steps = fields
    expected_products = start.bit_count() + max(0, start.bit_length() - 1)
    left, right, expected_euclid = denominator, radix, 0
    while right:
        left, right = right, left % right
        expected_euclid += 1
    if (
        type(digits) is not bytes
        or len(digits) != count
        or any(digit >= radix for digit in digits)
        or type(initial) is not int
        or not 0 <= initial < denominator
        or type(final) is not int
        or not 0 <= final < denominator
        or type(inverse) is not int
        or not 0 < inverse < denominator
        or (radix * inverse) % denominator != 1
        or type(euclid_steps) is not int
        or euclid_steps != expected_euclid
        or type(products) is not int
        or products != expected_products
        or type(steps) is not int
        or steps != count
    ):
        raise ValueError("invalid backward radix response")
    # Coprimality makes the forward seam invertible, so this equality binds
    # the proposed backward remainder to the exact source and clock.
    forward = numerator * pow(radix, start, denominator) % denominator
    if (forward * initial - numerator * numerator) % denominator:
        raise ValueError("backward radix source seam mismatch")
    state = initial
    for digit in digits:
        total = state + digit * denominator
        prior, remainder = divmod(total, radix)
        if remainder or prior >= denominator:
            raise ValueError("backward radix ordered seam mismatch")
        state = prior
    if state != final:
        raise ValueError("backward radix terminal seam mismatch")
    return BackwardRadixBand(
        source,
        radix,
        start,
        tuple(digits),
        initial,
        final,
        euclid_steps,
        products,
        steps,
    )
