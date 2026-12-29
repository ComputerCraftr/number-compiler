"""Finite, explicitly marked rational reversals without an orbit claim."""

from dataclasses import dataclass
from fractions import Fraction

from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import (
    digits_lsd,
    radix_width,
    value_from_lsd_digits,
)
from number_compiler.arithmetic.fields.radix_factors import radix_factors
from number_compiler.resources.budget_exhausted import BudgetExhausted


@dataclass(frozen=True, slots=True)
class RationalPhysicalCut:
    """Exact two-step finite value and its independently fixed markers."""

    value: Fraction
    source_width: int
    first_width: int
    preperiod: int
    tail_denominator: int
    work_used: int


def _marked_step(
    value: int, radix: int, multiplier: int, cut: int, scale: int
) -> tuple[int, int]:
    """Measure the integer part before reversing the entire marked word."""
    whole = value // scale
    width = radix_width(whole, radix) if whole else 0
    digits = digits_lsd(value, radix, width + cut)
    return multiplier * value_from_lsd_digits(reversed(digits), radix), width


def _scaled_prefix(source: Fraction, radix: int, cut: int) -> tuple[int, int, int]:
    """Read the transient once and close the coprime tail at the demanded cut."""
    denominator = source.denominator
    preperiod, residual = radix_factors(denominator, radix)
    transient = min(cut, preperiod)
    prefix, remainder = divmod(source.numerator * radix**transient, denominator)
    remaining = cut - transient
    if not remaining:
        return prefix, preperiod, residual
    # The radix-smooth factor divides both the scaled numerator and denominator.
    initial, excess = divmod(remainder, denominator // residual)
    if excess:
        raise ValueError("unresolved radix-smooth remainder")
    scale = radix**remaining
    tail, final = divmod(initial * scale, residual)
    if residual > 1 and final * pow(radix, -remaining, residual) % residual != initial:
        raise ValueError("inconsistent rational tail phase")
    return prefix * scale + tail, preperiod, residual


def rational_physical_cut(
    source: Fraction,
    radix: int,
    multiplier: int,
    cut: int,
    meter: HWorkMeter,
    *,
    max_state_bits: int,
) -> RationalPhysicalCut:
    """Issue a fixed-width two-step cut of canonical forward rational digits.

    Both markers are fixed by their respective integer parts before the next
    reversal. Zero-width markers retain all ``cut`` fractional positions.
    This finite operation does not assert a periodic or infinite orbit.
    """
    if type(source) is not Fraction:
        raise TypeError("rational physical source must be an exact fraction")
    if source < 0:
        raise ValueError("rational physical source must be nonnegative")
    radix = require_integer(radix, "radix", 2, 16)
    multiplier = require_integer(multiplier, "multiplier", 2)
    if multiplier >= radix:
        raise ValueError("rational multiplier must be smaller than radix")
    cut = require_integer(cut, "rational physical cut", 1, 4096)
    max_state_bits = require_integer(max_state_bits, "maximum state bits", 1)
    bits = (
        source.numerator.bit_length()
        + source.denominator.bit_length()
        + (cut + 2) * radix.bit_length()
        + 2 * multiplier.bit_length()
        + 4
    )
    if 4 * bits > max_state_bits:
        raise BudgetExhausted("rational physical cut exceeds state budget")
    meter.charge(
        16 * (cut + source.denominator.bit_length() + bits + 1) * (bits + 1) ** 2
    )

    prefix, preperiod, tail_denominator = _scaled_prefix(source, radix, cut)
    scale = radix**cut
    first, source_width = _marked_step(prefix, radix, multiplier, cut, scale)
    numerator, first_width = _marked_step(first, radix, multiplier, cut, scale)
    return RationalPhysicalCut(
        Fraction(numerator, scale),
        source_width,
        first_width,
        preperiod,
        tail_denominator,
        meter.used,
    )


@dataclass(slots=True)
class RationalPhysicalCFSource:
    """A singleton bracket from one explicitly requested finite source cut."""

    source: Fraction
    radix: int
    multiplier: int
    cut: int
    max_state_bits: int
    max_work: int
    issued: RationalPhysicalCut | None = None

    def bracket(self, source_digits: int) -> tuple[Fraction, Fraction]:
        if source_digits != self.cut:
            raise ValueError("rational physical cut differs from source demand")
        meter = HWorkMeter(self.max_work)
        self.issued = rational_physical_cut(
            self.source,
            self.radix,
            self.multiplier,
            self.cut,
            meter,
            max_state_bits=self.max_state_bits,
        )
        return self.issued.value, self.issued.value
