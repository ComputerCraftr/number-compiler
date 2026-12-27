"""Opt-in native open pairs on finite, independently checked source windows."""

import sys
from collections.abc import Callable
from typing import cast

from number_compiler.kernels import reflected_multiply_module

OpenHAction = Callable[[bytes, int, int, bool], object]
CheckedRadixAction = Callable[[int, int, int, int], object]
PiRadixAction = Callable[[int, int, int, int, int], object]


def resolve_open_h_pair() -> OpenHAction | None:
    """Resolve a local kernel only; it issues no source or seam authority."""
    action = getattr(reflected_multiply_module(), "open_even_h_pair", None)
    return cast(OpenHAction, action) if callable(action) else None


def resolve_checked_radix_window() -> CheckedRadixAction | None:
    """Resolve the optional window kernel; source authority stays with Python."""
    action = getattr(reflected_multiply_module(), "checked_radix_window", None)
    return cast(CheckedRadixAction, action) if callable(action) else None


def resolve_pi_radix_window() -> PiRadixAction | None:
    """Resolve the native pi issuer; Python remains the source authority."""
    action = getattr(reflected_multiply_module(), "pi_radix_window", None)
    return cast(PiRadixAction, action) if callable(action) else None


def checked_pi_radix_window(
    offset: int,
    radix: int,
    exponent: int,
    multiplier: int,
    width: int,
    encoded: int,
    source_cost: int,
    action: PiRadixAction,
    temporal_pairs: int = 1,
    *,
    packed_check: bool = False,
) -> tuple[int, ...] | None:
    """Check a native pi proposal against an independent certified floor."""
    packet = (
        action(offset, radix, exponent, multiplier, width)
        if temporal_pairs == 1
        else cast(Callable[..., object], action)(
            offset, radix, exponent, multiplier, width, temporal_pairs
        )
    )
    if packet is None:
        return None
    if type(packet) is not tuple:
        raise ValueError("invalid native pi window response")
    fields = cast(tuple[object, ...], packet)
    if len(fields) != 10:
        raise ValueError("invalid native pi window response")
    cost, divisions, chunks = fields[7:]
    if (
        type(cost) is not int
        or cost != source_cost
        or type(divisions) is not int
        or not 1 <= divisions <= 10000
        or type(chunks) is not int
        or chunks != 6 * divisions
    ):
        raise ValueError("invalid native pi source work")
    return _check_window(
        encoded,
        radix,
        multiplier,
        width,
        fields[:7],
        0 if sys.version_info >= (3, 13) else 1,
        temporal_pairs,
        packed_check,
    )


def checked_radix_window(
    encoded: int,
    radix: int,
    multiplier: int,
    width: int,
    action: CheckedRadixAction,
    temporal_pairs: int = 1,
    *,
    packed_check: bool = False,
) -> tuple[int, ...] | None:
    """Check the native digit decomposition of an already certified floor."""
    packet = (
        action(encoded, radix, multiplier, width)
        if temporal_pairs == 1
        else cast(Callable[..., object], action)(
            encoded, radix, multiplier, width, temporal_pairs
        )
    )
    if packet is None:
        return None
    if type(packet) is not tuple:
        raise ValueError("invalid checked radix window packet")
    return _check_window(
        encoded,
        radix,
        multiplier,
        width,
        cast(tuple[object, ...], packet),
        0 if sys.version_info >= (3, 13) else 2,
        temporal_pairs,
        packed_check,
    )


def _check_window(
    encoded: int,
    radix: int,
    multiplier: int,
    width: int,
    fields: tuple[object, ...],
    expected_transfers: int,
    temporal_pairs: int,
    packed_check: bool = False,
) -> tuple[int, ...]:
    if len(fields) != 7:
        raise ValueError("invalid checked radix window response")
    digits, quotient, output, divisions, chunks, pairs, transfers = fields
    if (
        type(digits) is not bytes
        or len(digits) != width
        or type(quotient) is not int
        or quotient < 0
        or quotient > encoded
        or type(output) is not bytes
        or len(output) != width - 2 * temporal_pairs
        or type(divisions) is not int
        or divisions != width
        or type(chunks) is not int
        or chunks != 6 * width
        or type(pairs) is not int
        or pairs
        != temporal_pairs * ((width - 1) // 2)
        - temporal_pairs * (temporal_pairs - 1) // 2
        or type(transfers) is not int
        or transfers != expected_transfers
        or any(d >= radix for d in digits)
        or any(d >= radix for d in output)
    ):
        raise ValueError("invalid checked radix window response")
    value = quotient
    for digit in digits:
        value = value * radix + digit
        if value > encoded:
            raise ValueError("checked radix window source mismatch")
    if value != encoded:
        raise ValueError("checked radix window source mismatch")
    if packed_check:
        if (radix, multiplier) != (10, 2) or temporal_pairs < 2:
            raise ValueError("packed check requires a decimal two-reversal halo")
        from .temporal_packed_diagonal import packed_diagonal_middle

        checked_word = packed_diagonal_middle(
            _pack_decimal_nibbles(digits), temporal_pairs, source_width=width
        )
        matches = checked_word == _pack_decimal_nibbles(output)
    else:
        from number_compiler.arithmetic.carry.ordered_radix_response import (
            OrderedRadixResponse,
        )

        checked = bytearray(digits)
        response = OrderedRadixResponse(radix, multiplier)
        for _ in range(temporal_pairs):
            checked = response.open_window(checked)
        matches = output == bytes(checked)
    if not matches:
        raise ValueError("checked radix window action mismatch")
    return tuple(output)


def packed_window_work(width: int, temporal_pairs: int) -> int:
    """Conservatively reserve packed operand, row-bit and conversion work."""
    active = temporal_pairs * (width - temporal_pairs + 1)
    workspace = 20 * ((4 * width + 63) // 64) + 2 * width
    return 16 * width + 137 * (4 * active + 4 * temporal_pairs) + workspace


def _pack_decimal_nibbles(digits: bytes) -> int:
    """Pack checked decimal digits in source order, retaining leading zeros."""
    packed = bytearray((len(digits) + 1) // 2)
    offset = len(digits) % 2
    for position, digit in enumerate(digits):
        index = position + offset
        packed[index // 2] |= digit << (4 if index % 2 == 0 else 0)
    return int.from_bytes(packed, "big")


def try_open_h_pair(
    window: bytearray, radix: int, multiplier: int, *, action: OpenHAction | None = None
) -> bytearray | None:
    """Advance a supplied window's strict interior; absence declines cleanly.

    This binding does not authenticate an infinite source, infer a seam or
    power a temporal action. The caller retains source and work admission.
    """
    if action is None:
        action = resolve_open_h_pair()
    if action is None:
        return None
    result: object = None
    values: tuple[object, ...] = ()
    digits: object = None
    ports: object = None
    try:
        result = action(bytes(window), radix, multiplier, False)
        if type(result) is not tuple:
            raise ValueError("invalid open H native response")
        values = cast(tuple[object, ...], result)
        if len(values) != 2:
            raise ValueError("invalid open H native response")
        digits, ports = values
        if (
            type(digits) is not bytes
            or len(digits) != len(window) - 2
            or any(digit >= radix for digit in digits)
            or ports != b""
        ):
            raise ValueError("invalid open H native response")
        return bytearray(digits)
    finally:
        result = None
        values = ()
        digits = None
        ports = None
