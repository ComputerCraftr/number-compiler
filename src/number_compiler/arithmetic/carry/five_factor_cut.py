"""Exact decimal cut action shared by the raw 15 and correction 5 lanes."""

from __future__ import annotations


def _five_factor(exponent: int, depth: int) -> tuple[int, int, int]:
    """Factor out the guaranteed common 5-primary part before powering."""
    cancelled = min(exponent, depth)
    scale = 5**cancelled
    ring = (1 << depth) * 5 ** (depth - cancelled)
    remaining = exponent - cancelled
    if cancelled == depth:
        remaining %= 1 << max(0, depth - 2)  # 5 has order 2^(depth-2) for depth >= 2.
    gain: int = pow(5, remaining, ring) if remaining else 1
    return scale, ring, gain


def five_power_cut(exponent: int, depth: int) -> int:
    """Return the exact decimal suffix of 5**exponent, without visiting rows."""
    scale, _, gain = _five_factor(exponent, depth)
    return scale * gain


def paired_five_factor_cut(
    exponent: int, depth: int, source: int, correction: int
) -> tuple[int, int]:
    """Issue the raw and signed-correction suffixes from a common cut.

    This is pure arithmetic. The caller must bind both input lanes to its
    original source and independently check any claimed receiving endpoint.
    Signed subtraction occurs in the *reduced* ring before lifting it back.
    """
    scale, ring, gain = _five_factor(exponent, depth)
    # Once the 5-primary component is gone, 3 also has a dyadic period.
    triple_exponent = (
        exponent % (1 << (depth - 2)) if exponent >= depth and depth >= 3 else exponent
    )
    triple_gain: int = pow(3, triple_exponent, ring) if triple_exponent else 1
    raw = triple_gain * (source % ring) % ring
    lifted_raw = scale * (gain * raw % ring)
    if not correction:
        return lifted_raw, lifted_raw
    signed = (raw - correction) % ring
    return lifted_raw, scale * (gain * signed % ring)
