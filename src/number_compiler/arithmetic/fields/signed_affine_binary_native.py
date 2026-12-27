"""Independently check a bounded native signed affine binary proposal."""

from fractions import Fraction
from typing import TYPE_CHECKING, cast

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.certified_real import AffineRoot


def try_signed_affine_binary(
    source: "Fraction | AffineRoot",
    coefficient: int,
    offset: int,
    start: int,
    count: int,
    places: int,
    *,
    quadratic_radicand: bool,
) -> tuple[int, ...] | None:
    """Check a single native floor against its exact source inequalities."""
    from number_compiler.arithmetic.fields.certified_real import AffineRoot

    if not -32 <= start <= 32 or not 1 <= count <= 64 or places > 32:
        return None
    if isinstance(source, Fraction):
        kind = 1 if quadratic_radicand else 0
        a, b, c, d = source.numerator, 0, 0, source.denominator
    elif type(source) is AffineRoot and source.b == 1:
        kind = 2
        a, b, c, d = source.a, source.b, source.c, source.d
    else:
        return None
    if not 0 <= a <= 255 or not 1 <= d <= 255 or not 0 <= c <= 255:
        return None
    from number_compiler.kernels import reflected_multiply_module

    action = getattr(reflected_multiply_module(), "signed_affine_binary", None)
    if not callable(action):
        return None
    proposal: object = action(kind, a, b, c, d, coefficient, offset, start, count)
    if proposal is None:
        return None
    if type(proposal) is not tuple:
        raise ValueError("invalid native signed binary proposal")
    packet = cast(tuple[object, ...], proposal)
    if len(packet) != 9:
        raise ValueError("invalid native signed binary proposal")
    floor, exact, digits, steps, trials, operations, anchors, divisions, chunks = packet
    if (
        type(floor) is not int
        or floor < 0
        or floor.bit_length() > places + (2 * abs(coefficient)).bit_length()
        or type(exact) is not int
        or exact not in (0, 1)
        or type(digits) is not bytes
        or len(digits) != count
        or any(digit not in (0, 1) for digit in digits)
        or type(steps) is not int
        or type(trials) is not int
        or type(operations) is not int
        or steps != (0 if kind == 0 else places)
        or not (0 if kind == 0 else places) <= trials <= 2 * places
        or operations != 8 * steps + 6 * trials
        or type(anchors) is not int
        or anchors != (0 if kind == 0 else 4)
        or type(divisions) is not int
        or divisions != (places + 2 if kind == 2 else 1)
        or type(chunks) is not int
        or chunks != (6 * (divisions - 1) if kind == 2 else 0)
    ):
        raise ValueError("invalid native signed binary accounting")
    magnitude = abs(coefficient) << places
    if kind == 0:
        numerator = a * magnitude
        lower, upper = floor * d, (floor + 1) * d
    elif kind == 1:
        numerator = a * magnitude * magnitude
        lower, upper = floor * floor * d, (floor + 1) * (floor + 1) * d
    else:
        numerator = c * magnitude * magnitude
        low = floor * d - a * magnitude
        high = (floor + 1) * d - a * magnitude
        if high <= 0 or (low > 0 and low * low > numerator):
            raise ValueError("native signed binary source mismatch")
        if high * high <= numerator or exact:
            raise ValueError("native signed binary source mismatch")
        lower = -1
        upper = 0
    if kind != 2 and (
        not lower <= numerator < upper or bool(exact) != (lower == numerator)
    ):
        raise ValueError("native signed binary source mismatch")
    value = (floor if coefficient > 0 else -floor - int(not exact)) + (offset << places)
    if value < 0 or any(
        digit != (value >> (places - start - index)) & 1
        for index, digit in enumerate(digits)
    ):
        raise ValueError("native signed binary digit mismatch")
    return tuple(digits)
