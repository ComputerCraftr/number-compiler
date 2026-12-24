"""Opt-in native one-pair action on an already issued finite window."""

from collections.abc import Callable
from typing import cast

from number_compiler.kernels import reflected_multiply_module

OpenHAction = Callable[[bytes, int, int, bool], object]


def resolve_open_h_pair() -> OpenHAction | None:
    """Resolve a local kernel only; it issues no source or seam authority."""
    action = getattr(reflected_multiply_module(), "open_even_h_pair", None)
    return cast(OpenHAction, action) if callable(action) else None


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
