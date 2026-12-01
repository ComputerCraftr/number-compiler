"""Receive a source-certified cyclic dyadic affine action at one phase."""

from __future__ import annotations

from number_compiler.arithmetic.fields.two_adic import v2_positive


def cyclic_normalized_residue(
    *,
    source: int,
    period: int,
    gain: int,
    offset: int,
    steps: int,
    bits: int,
    prefix_gain: int,
    prefix_offset: int,
) -> int:
    """Project an authenticated motif without expanding its repetitions.

    The caller authenticates the motif and supplies its affine phase prefix.
    Offset uses the signed law x' = (gain*x + offset) / 2**period.
    """
    if (
        any(
            type(value) is not int
            for value in (
                source,
                period,
                gain,
                offset,
                steps,
                bits,
                prefix_gain,
                prefix_offset,
            )
        )
        or source <= 0
        or not 1 <= period <= 8191
        or gain <= 0
        or gain % 2 == 0
        or steps < 0
        or not 0 <= bits <= 65536
        or prefix_gain <= 0
        or prefix_gain % 2 == 0
        or gain.bit_length() > 2 * period + 1
        or offset.bit_length() > 2 * period + 1
        or prefix_gain.bit_length() > 2 * period + 1
        or prefix_offset.bit_length() > 2 * period + 1
    ):
        raise ValueError("invalid cyclic dyadic projection")
    denominator = (1 << period) - gain
    defect = denominator * source - offset
    if defect and steps > v2_positive(abs(defect)):
        raise ValueError("cyclic projection exceeds its source valuation guard")
    copies, phase = divmod(steps, period)
    rotated_numerator = prefix_gain * offset + denominator * prefix_offset
    if rotated_numerator % (1 << phase):
        raise ValueError("cyclic projection has an inconsistent phase")
    rotated_offset = rotated_numerator >> phase
    if not bits:
        return 0
    modulus = 1 << bits
    correction = 0
    if defect:
        correction = (
            pow(gain, copies, modulus) * prefix_gain * (defect >> steps)
        ) % modulus
    return (correction + rotated_offset) * pow(denominator, -1, modulus) % modulus
