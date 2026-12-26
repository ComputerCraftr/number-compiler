"""Budgeted integer enclosures for nonnegative integer offsets of pi."""

from collections.abc import Callable
from dataclasses import dataclass

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix_scale import radix_scale, scale_product
from number_compiler.resources.budget_exhausted import BudgetExhausted


@dataclass(frozen=True, slots=True)
class PiOffset:
    """The exact real ``offset + pi``; no caller-supplied prefix is trusted."""

    offset: int = 0

    def __post_init__(self) -> None:
        require_integer(self.offset, "pi integer offset", 0)


def atan_scaled_bounds(
    denominator: int, scale: int, charge: Callable[[int], None]
) -> tuple[int, int]:
    """Enclose scale*atan(1/denominator) by signed alternating sums."""
    require_integer(denominator, "arctangent denominator", 2)
    require_integer(scale, "arctangent scale", 1)
    power = denominator
    square = denominator * denominator
    signed = negative_rounds = positive_rounds = index = 0
    while power <= scale // (2 * index + 1):
        charge(scale.bit_length() + power.bit_length() + 1)
        divisor = power * (2 * index + 1)
        quotient, remainder = divmod(scale, divisor)
        if index % 2:
            signed -= quotient
            negative_rounds += int(remainder != 0)
        else:
            signed += quotient
            positive_rounds += int(remainder != 0)
        index += 1
        if power > scale // square:
            break
        power *= square
    # Each remainder contributes one unit on its signed side. The first
    # omitted alternating term contributes one further unit on its side.
    if index % 2:
        negative_rounds += 1
    else:
        positive_rounds += 1
    return signed - negative_rounds, signed + positive_rounds


def pi_scaled_floor(
    source: PiOffset,
    digits: int,
    max_state_bits: int,
    charge: Callable[[int], None],
    *,
    radix: int = 8,
) -> int:
    """Prove floor((offset+pi)*radix**digits) with exact rational bounds."""
    if type(source) is not PiOffset:
        raise TypeError("pi source must be PiOffset")
    require_integer(radix, "source radix", 2, 36)
    require_integer(digits, "source digits", 0, 4096)
    require_integer(max_state_bits, "maximum state bits", 1)
    extra = 8
    while True:
        precision = digits + extra
        if precision > 8192:
            raise BudgetExhausted("pi prefix exceeds precision budget")
        charge((radix - 1).bit_length() * precision + source.offset.bit_length() + 1)
        scale = radix_scale(radix, precision, max_state_bits, label="pi-source")
        lo5, hi5 = atan_scaled_bounds(5, scale, charge)
        lo239, hi239 = atan_scaled_bounds(239, scale, charge)
        lo = scale_product(lo5, 16, max_state_bits, label="pi-source") - scale_product(
            hi239, 4, max_state_bits, label="pi-source"
        )
        hi = scale_product(hi5, 16, max_state_bits, label="pi-source") - scale_product(
            lo239, 4, max_state_bits, label="pi-source"
        )
        anchor = scale_product(source.offset, scale, max_state_bits, label="pi-source")
        if lo < 0 or hi < lo or (anchor + hi).bit_length() > max_state_bits:
            raise BudgetExhausted("pi enclosure exceeds state budget")
        divisor = radix_scale(radix, extra, max_state_bits, label="pi-source")
        lower, upper = (anchor + lo) // divisor, (anchor + hi) // divisor
        if lower == upper:
            return lower
        extra *= 2
