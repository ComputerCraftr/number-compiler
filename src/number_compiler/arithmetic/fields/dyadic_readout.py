"""Backward precision and exact division for affine low-bit readouts."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class DyadicReadout:
    """The action (multiplier * x + correction) / (2**shift * odd_divisor).

    The caller owns the domain and issues a correction modulo the demanded
    numerator precision. The low bits also check the exact dyadic division.
    """

    multiplier: int
    shift: int = 0
    odd_divisor: int = 1

    def __post_init__(self) -> None:
        if self.multiplier <= 0 or self.shift < 0 or self.odd_divisor <= 0:
            raise ValueError("invalid exact affine division")
        if self.odd_divisor % 2 == 0:
            raise ValueError("the residual divisor must be odd")

    def numerator_bits(self, output_bits: int) -> int:
        return output_bits + self.shift if output_bits else 0

    def input_bits(self, output_bits: int) -> int:
        valuation = (self.multiplier & -self.multiplier).bit_length() - 1
        return max(0, self.numerator_bits(output_bits) - valuation)

    def apply(
        self,
        value: int,
        correction: int,
        *,
        output_bits: int,
        input_bits: int,
        correction_bits: int,
    ) -> int:
        if min(output_bits, input_bits, correction_bits) < 0:
            raise ValueError("negative affine precision")
        if not output_bits:
            return 0
        needed = self.numerator_bits(output_bits)
        if input_bits < self.input_bits(output_bits) or correction_bits < needed:
            raise ValueError("insufficient affine input or correction precision")
        numerator = (self.multiplier * value + correction) % (1 << needed)
        if numerator % (1 << self.shift):
            raise ValueError("affine numerator is not exactly divisible by its shift")
        modulus = 1 << output_bits
        return (numerator >> self.shift) * pow(self.odd_divisor, -1, modulus) % modulus
