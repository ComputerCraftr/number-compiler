"""Exact finite marked cuts of certified forward sources, not backward streams."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.certified_real import (
    AffineRoot,
    CertifiedReal,
    certified_scaled_floor,
    source_bits,
)
from number_compiler.arithmetic.fields.integer_root import integer_root
from number_compiler.arithmetic.fields.radix_scale import (
    marked_action,
    radix_scale,
    scale_product,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted


@dataclass(frozen=True, slots=True)
class QuadraticPhysicalCut:
    """One exact finite fixed-scale value with its original and first markers."""

    value: Fraction
    source_width: int
    first_width: int
    work_used: int
    skipped_ticks: int


@dataclass(slots=True)
class QuadraticCutCFSource:
    """Issue a singleton bracket for one explicit finite forward-digit cut."""

    radicand: int | Fraction | CertifiedReal
    radix: int
    multiplier: int
    cut: int
    max_state_bits: int
    max_work: int
    ticks: int = 2
    issued: QuadraticPhysicalCut | None = None
    degree: int = 2

    def __post_init__(self) -> None:
        require_integer(self.degree, "marked root degree", 1, 64)
        if not isinstance(self.radicand, Fraction) and self.degree != 2:
            raise ValueError("root degree requires an exact rational radicand")
        if isinstance(self.radicand, int):
            require_integer(self.radicand, "quadratic radicand", 1)
        elif isinstance(self.radicand, Fraction):
            if self.radicand < 0:
                raise ValueError("marked radicand must be nonnegative")
        else:
            source_bits(self.radicand)
        require_integer(self.radix, "radix", 2, 16)
        require_integer(self.multiplier, "multiplier", 2)
        if self.multiplier >= self.radix:
            raise ValueError("quadratic multiplier must be smaller than radix")
        require_integer(self.cut, "quadratic physical cut", 1, 4096)
        require_integer(self.max_state_bits, "maximum state bits", 1)
        require_integer(self.ticks, "physical ticks", 1)
        require_integer(self.max_work, "maximum work", 0)

    def bracket(self, source_digits: int) -> tuple[Fraction, Fraction]:
        if source_digits != self.cut:
            raise ValueError("quadratic physical cut differs from source demand")
        seed = self.radicand
        if isinstance(seed, int):
            size = seed.bit_length()
        elif isinstance(seed, Fraction):
            size = max(seed.numerator.bit_length(), seed.denominator.bit_length())
        else:
            size = 4 * source_bits(seed)
        bits = (
            size
            + self.degree * self.cut * self.radix.bit_length()
            + self.multiplier.bit_length()
            + 3
        )
        if bits > self.max_state_bits:
            raise BudgetExhausted("quadratic physical cut exceeds state budget")
        meter = HWorkMeter(self.max_work)
        # Charge source construction, fixed-width reversal and products up front.
        meter.charge(8 * (self.cut + bits + 1) * (bits + 1) ** 2)
        if isinstance(seed, Fraction):
            # The exact scaled floor is the integer root of the quotient.
            if self.degree > 2:
                # Each root comparison uses only products no larger than its
                # input. Reserve all binary-search comparisons before scaling.
                root_bits = seed.numerator.bit_length() + (
                    self.degree * self.cut * self.radix.bit_length()
                )
                iterations = (root_bits + self.degree - 1) // self.degree + 1
                meter.charge(
                    8
                    * (iterations + 1)
                    * (self.degree.bit_length() + 1)
                    * (root_bits + 1) ** 2
                )
            power = radix_scale(
                self.radix,
                self.degree * self.cut,
                self.max_state_bits,
                label="marked root",
            )
            target = scale_product(
                seed.numerator, power, self.max_state_bits, label="marked root"
            )
            floor = integer_root(
                target // seed.denominator,
                self.degree,
                sqrt_floor=isqrt,
                max_bits=self.max_state_bits,
            )
        else:
            source = AffineRoot(0, 1, seed, 1) if isinstance(seed, int) else seed
            floor = certified_scaled_floor(
                source, self.cut, self.max_state_bits, meter.charge, radix=self.radix
            )
        numerator, scale, source_width, first_width, skipped = marked_action(
            floor,
            self.radix,
            self.multiplier,
            self.cut,
            self.max_state_bits,
            self.ticks,
            meter.charge,
        )
        if isinstance(seed, int) and not first_width:
            raise ValueError("quadratic first cut has no integer marker")
        result = Fraction(numerator, scale)
        self.issued = QuadraticPhysicalCut(
            result, source_width, first_width, meter.used, skipped
        )
        return result, result
