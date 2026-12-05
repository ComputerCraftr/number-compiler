"""Exact decimal cut action shared by the raw 15 and correction 5 lanes."""

from __future__ import annotations


def _five_factor(exponent: int, depth: int) -> tuple[int, int, int]:
    """Factor out the guaranteed common 5-primary part before powering."""
    cancelled = min(exponent, depth)
    scale: int = 5**cancelled
    five_primary: int = 5 ** (depth - cancelled)
    ring = (1 << depth) * five_primary
    remaining = exponent - cancelled
    if cancelled == depth:
        remaining %= 1 << max(0, depth - 2)  # 5 has order 2^(depth-2) for depth >= 2.
    gain: int = pow(5, remaining, ring) if remaining else int(ring > 1)
    return scale, ring, gain


def five_power_cut(exponent: int, depth: int) -> int:
    """Return the exact decimal suffix of 5**exponent, without visiting rows."""
    scale, _, gain = _five_factor(exponent, depth)
    return scale * gain


def _paired_five_factor_cut(
    exponent: int, depth: int, source: int, correction: int, unit_depth: int
) -> tuple[int, int, int]:
    action_depth = max(depth, unit_depth)
    scale, ring, gain = _five_factor(exponent, action_depth)
    # Once the 5-primary component is gone, 3 also has a dyadic period.
    triple_exponent = exponent
    if exponent >= action_depth:
        phase_bits = max(1, action_depth - 2) if action_depth >= 2 else 0
        triple_exponent %= 1 << phase_bits
    triple_gain: int = pow(3, triple_exponent, ring) if triple_exponent else 1
    raw_gain = gain * triple_gain % ring
    raw = raw_gain * (source % ring) % ring
    signed = (raw - gain * (correction % ring)) % ring if correction else raw
    lifted_raw = scale * raw
    physical = scale * signed
    if depth < action_depth:
        modulus = 10**depth
        lifted_raw %= modulus
        physical %= modulus
    unit = 0
    if unit_depth:
        # This projects the same source-independent action, never the raw lane.
        unit = scale * raw_gain
        if unit_depth < action_depth:
            unit %= 10**unit_depth
    return lifted_raw, physical, unit


def paired_five_factor_cut(
    exponent: int, depth: int, source: int, correction: int
) -> tuple[int, int]:
    """Issue exact raw and signed-correction suffixes from a common cut.

    The caller must authenticate both inputs and independently verify any
    claimed receiving endpoint.
    """
    raw, physical, _ = _paired_five_factor_cut(exponent, depth, source, correction, 0)
    return raw, physical


def paired_five_factor_cut_with_unit(
    exponent: int, depth: int, source: int, correction: int, unit_depth: int
) -> tuple[int, int, int]:
    """Also project the same exponent's source-independent unit multiplier."""
    return _paired_five_factor_cut(exponent, depth, source, correction, unit_depth)
