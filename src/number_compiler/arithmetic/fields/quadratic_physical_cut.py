"""Exact finite marked cuts of quadratic forward sources, not backward streams."""

from dataclasses import dataclass
from fractions import Fraction

from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.certified_real import (
    AffineRoot,
    certified_scaled_floor,
)
from number_compiler.arithmetic.fields.radix import radix_width, reverse_radix_integer
from number_compiler.arithmetic.fields.radix_scale import radix_scale, scale_product
from number_compiler.resources.budget_exhausted import BudgetExhausted


@dataclass(frozen=True, slots=True)
class QuadraticPhysicalCut:
    """One exact finite two-step value with its original and first markers."""

    value: Fraction
    source_width: int
    first_width: int
    work_used: int


@dataclass(slots=True)
class QuadraticCutCFSource:
    """Issue a singleton bracket for one explicit finite forward-digit cut."""

    radicand: int
    radix: int
    multiplier: int
    cut: int
    max_state_bits: int
    max_work: int
    issued: QuadraticPhysicalCut | None = None

    def __post_init__(self) -> None:
        require_integer(self.radicand, "quadratic radicand", 1)
        require_integer(self.radix, "radix", 2, 16)
        require_integer(self.multiplier, "multiplier", 2)
        if self.multiplier >= self.radix:
            raise ValueError("quadratic multiplier must be smaller than radix")
        require_integer(self.cut, "quadratic physical cut", 1, 4096)
        require_integer(self.max_state_bits, "maximum state bits", 1)
        require_integer(self.max_work, "maximum work", 0)

    def bracket(self, source_digits: int) -> tuple[Fraction, Fraction]:
        if source_digits != self.cut:
            raise ValueError("quadratic physical cut differs from source demand")
        bits = (
            self.radicand.bit_length()
            + 2 * self.cut * self.radix.bit_length()
            + self.multiplier.bit_length()
            + 3
        )
        if bits > self.max_state_bits:
            raise BudgetExhausted("quadratic physical cut exceeds state budget")
        meter = HWorkMeter(self.max_work)
        # Charge source construction, fixed-width reversal and products up front.
        meter.charge(8 * (self.cut + bits + 1) * (bits + 1) ** 2)
        source = AffineRoot(0, 1, self.radicand, 1)
        floor = certified_scaled_floor(
            source, self.cut, self.max_state_bits, meter.charge, radix=self.radix
        )
        scale = radix_scale(
            self.radix, self.cut, self.max_state_bits, label="quadratic physical cut"
        )
        whole = floor // scale
        if whole == 0:
            raise ValueError(
                "quadratic physical cut requires an integer-bearing source"
            )
        source_width = radix_width(whole, self.radix, charge_bits=meter.charge)
        first = scale_product(
            reverse_radix_integer(floor, self.radix),
            self.multiplier,
            self.max_state_bits,
            label="quadratic first cut",
        )
        if first < scale:
            raise ValueError("quadratic first cut has no integer marker")
        first_width = (
            radix_width(first, self.radix, charge_bits=meter.charge) - self.cut
        )
        numerator = scale_product(
            self.multiplier,
            reverse_radix_integer(first, self.radix),
            self.max_state_bits,
            label="quadratic second cut",
        )
        result = Fraction(numerator, scale)
        self.issued = QuadraticPhysicalCut(
            result, source_width, first_width, meter.used
        )
        return result, result
