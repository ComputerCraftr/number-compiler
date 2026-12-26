"""Bounded forward projections of the previous Fermat-factor product."""

from __future__ import annotations


def previous_product_low_bits(index: int, width: int, *, max_bits: int) -> int:
    """Return low bits of the exact product F_0 ... F_(index-1)."""
    if any(type(value) is not int or value < 0 for value in (index, width, max_bits)):
        raise ValueError("invalid Fermat product projection")
    if width > max_bits:
        raise ValueError("Fermat product projection exceeds its bit budget")
    if not width:
        return 0
    # The product is 2^(2^index)-1. Compare symbolically before forming
    # the exponent, which may exceed the requested projection by far.
    bits = width if index >= width.bit_length() else min(width, 1 << index)
    return (1 << bits) - 1
