"""Source-checked backward radix windows for reduced periodic fractions."""

from __future__ import annotations

import os
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from typing import Literal, cast

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import radix_width
from number_compiler.arithmetic.fields.radix_factors import radix_prefix_tail
from number_compiler.arithmetic.fields.radix_scale import reverse_fixed
from number_compiler.resources.budget_exhausted import BudgetExhausted


def backward_radix_action() -> object:
    """Find the optional shared issuer for an admitted request."""
    from number_compiler.kernels import reverse_quotients_module

    return getattr(reverse_quotients_module(), "backward_radix_band", None)


@dataclass(frozen=True, slots=True)
class BackwardRadixBand:
    """One checked, source-bound backward band in chronological order."""

    source: Fraction
    radix: int
    start: int
    digits: tuple[int, ...]
    initial_remainder: int
    final_remainder: int
    euclid_steps: int
    power_products: int
    digit_steps: int


def backward_radix_work_bound(count: int, start: int, denominator: int) -> int:
    """Bound the native proposal and independent ordered-source check."""
    count = require_integer(count, "backward radix count", 0)
    start = require_integer(start, "backward radix start", 0)
    denominator = require_integer(denominator, "backward radix denominator", 2)
    return 12 * count + 6 * start.bit_length() + 8 * denominator.bit_length() + 16


def checked_backward_band(
    source: Fraction,
    radix: int,
    start: int,
    count: int,
    *,
    max_work: int,
) -> BackwardRadixBand | None:
    """Try a bounded native proposal, then check its exact source and seams.

    The first digit precedes ``start``; subsequent digits move further back.
    Unsupported fractions, missing native code and unfunded speculation
    decline so that the caller keeps its existing source and budget policy.
    """
    if type(source) is not Fraction:
        raise TypeError("backward radix source must be an exact fraction")
    radix = require_integer(radix, "backward radix", 2)
    start = require_integer(start, "backward radix start", 0)
    count = require_integer(count, "backward radix count", 0)
    max_work = require_integer(max_work, "backward radix work", 0)
    numerator, denominator = source.numerator, source.denominator
    if (
        not 0 < numerator < denominator <= 2**31 - 1
        or radix > 36
        or count > 4096
        or start > 2**63 - 1
        or gcd(numerator, denominator) != 1
        or gcd(radix, denominator) != 1
        or backward_radix_work_bound(count, start, denominator) > max_work
        or os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX") != "1"
    ):
        return None
    action = backward_radix_action()
    if not callable(action):
        return None
    packet: object = action(numerator, denominator, radix, start, count)
    if packet is None:
        return None
    if type(packet) is not tuple:
        raise ValueError("invalid backward radix response")
    fields = cast(tuple[object, ...], packet)
    if len(fields) != 7:
        raise ValueError("invalid backward radix response")
    digits, initial, final, inverse, euclid_steps, products, steps = fields
    expected_products = start.bit_count() + max(0, start.bit_length() - 1)
    left, right, expected_euclid = denominator, radix, 0
    while right:
        left, right = right, left % right
        expected_euclid += 1
    if (
        type(digits) is not bytes
        or len(digits) != count
        or any(digit >= radix for digit in digits)
        or type(initial) is not int
        or not 0 <= initial < denominator
        or type(final) is not int
        or not 0 <= final < denominator
        or type(inverse) is not int
        or not 0 < inverse < denominator
        or (radix * inverse) % denominator != 1
        or type(euclid_steps) is not int
        or euclid_steps != expected_euclid
        or type(products) is not int
        or products != expected_products
        or type(steps) is not int
        or steps != count
    ):
        raise ValueError("invalid backward radix response")
    # Coprimality makes the forward seam invertible, so this equality binds
    # the proposed backward remainder to the exact source and clock.
    forward = numerator * pow(radix, start, denominator) % denominator
    if (forward * initial - numerator * numerator) % denominator:
        raise ValueError("backward radix source seam mismatch")
    state = initial
    for digit in digits:
        total = state + digit * denominator
        prior, remainder = divmod(total, radix)
        if remainder or prior >= denominator:
            raise ValueError("backward radix ordered seam mismatch")
        state = prior
    if state != final:
        raise ValueError("backward radix terminal seam mismatch")
    return BackwardRadixBand(
        source,
        radix,
        start,
        tuple(digits),
        initial,
        final,
        euclid_steps,
        products,
        steps,
    )


@dataclass(frozen=True, slots=True)
class ForwardRadixResidue:
    """Exact LSF residue and intrinsically derived eventual tail class.

    This arithmetic result does not bind a backward stream or authenticate
    a physical marker, overflow width, or real expansion.
    """

    source: Fraction
    multiplier: int
    radix: int
    digits: int
    residue: int
    quotient: Fraction
    tail: Literal["zero", "maximal", "periodic"]
    work_used: int


def forward_radix_residue(
    source: Fraction,
    multiplier: int,
    radix: int,
    digits: int,
    *,
    max_state_bits: int,
    max_work: int,
    allow_zero: bool = False,
) -> ForwardRadixResidue:
    """Compute the fixed-width LSF residue and exact remaining rational quotient.

    Tail classification is eventual, not a claim that the quotient has already
    reached zero or minus one. The reduced multiplied denominator must be a
    radix unit. This primitive does not issue a two-sided marked source.
    """
    if type(source) is not Fraction:
        raise TypeError("forward radix source must be an exact fraction")
    multiplier = require_integer(multiplier, "forward radix multiplier", 1)
    radix = require_integer(radix, "forward radix", 2)
    digits = require_integer(digits, "forward radix digits", 1)
    max_state_bits = require_integer(max_state_bits, "forward radix state", 1)
    max_work = require_integer(max_work, "forward radix work", 0)
    bits = max(
        digits * radix.bit_length() + 1,
        abs(source.numerator).bit_length() + multiplier.bit_length(),
        source.denominator.bit_length(),
    )
    if 2 * bits > max_state_bits:
        raise BudgetExhausted("forward radix state cap exceeded")
    work = 8 * (digits + 1) * (bits + 1) ** 2
    if work > max_work:
        raise BudgetExhausted("forward radix work cap exceeded")
    value = source * multiplier
    if gcd(value.denominator, radix) != 1:
        raise ValueError("forward radix denominator is not a radix unit")
    modulus = radix**digits
    residue = value.numerator * cast(int, pow(value.denominator, -1, modulus)) % modulus
    if residue == 0 and allow_zero is not True:
        raise ValueError("forward radix residue is zero or unresolved")
    quotient = (value - residue) / modulus
    if value.denominator != 1:
        tail: Literal["zero", "maximal", "periodic"] = "periodic"
    elif value.numerator < 0:
        tail = "maximal"
    else:
        tail = "zero"
    return ForwardRadixResidue(
        source, multiplier, radix, digits, residue, quotient, tail, work
    )


@dataclass(frozen=True, slots=True)
class PairedRationalRadixSource:
    """The LSF stream starts with the whole digits, then the transient
    and repeating digits in reading order. Width counts whole digits only.
    """

    source: Fraction
    radix: int
    multiplier: int
    integer_width: int
    period: tuple[int, ...]
    preperiod: int
    lsf_source: Fraction
    multiplied: ForwardRadixResidue
    work_used: int


def _check_paired_request(
    source: Fraction,
    radix: int,
    multiplier: int,
    max_period: int,
    max_state_bits: int,
    max_work: int,
) -> int:
    """Validate admission and return its finite remainder-state envelope.

    A reduced denominator q gives at most q distinct long-division
    remainders, including the transient and the first repeating return.
    Zero continuation requires no extra digit, while q=1 retains the
    positive cap required by the existing issuer.
    """
    if type(source) is not Fraction:
        raise TypeError("paired radix source must be an exact fraction")
    radix = require_integer(radix, "paired radix", 2)
    multiplier = require_integer(multiplier, "paired radix multiplier", 1)
    if not 2 <= multiplier < radix:
        raise ValueError("paired radix multiplier must satisfy 2 <= m < radix")
    max_period = require_integer(max_period, "paired radix period cap", 1)
    max_state_bits = require_integer(max_state_bits, "paired radix state", 1)
    max_work = require_integer(max_work, "paired radix work", 0)
    if source < 0:
        raise ValueError("paired radix source must be nonnegative")
    return min(max_period, max(1, source.denominator))


def paired_rational_radix_source(
    source: Fraction,
    radix: int,
    multiplier: int,
    precision: int,
    *,
    max_period: int,
    max_state_bits: int,
    max_work: int,
    eventual: bool = False,
    physical_cut: int | None = None,
) -> PairedRationalRadixSource:
    """Issue a rational period and its source-linked LSF stream.

    The first-return remainder checks the period and phase. Eventual
    mode spends the same digit cap on the transient and the first return.
    An exact zero remainder certifies the period (0,) without another digit.
    """
    max_period = _check_paired_request(
        source, radix, multiplier, max_period, max_state_bits, max_work
    )
    precision = require_integer(precision, "paired radix precision", 1)
    source_bits = max(1, source.numerator.bit_length(), source.denominator.bit_length())
    bits = max(
        (source_bits + max_period) * radix.bit_length() + multiplier.bit_length() + 2,
        precision * radix.bit_length() + multiplier.bit_length() + 2,
    )
    if 2 * bits > max_state_bits:
        raise BudgetExhausted("paired radix state cap exceeded")
    source_work = 16 * (source_bits + max_period + 1) * (bits + 1) ** 2
    residue_work = 8 * (precision + 1) * (bits + 1) ** 2
    if source_work + residue_work > max_work:
        raise BudgetExhausted("paired radix work cap exceeded")
    if type(eventual) is not bool:
        raise TypeError("eventual selection must be boolean")
    if physical_cut is not None:
        require_integer(physical_cut, "paired radix physical cut", 1)
    whole = source.numerator // source.denominator
    if not eventual and (
        source.denominator == 1 or gcd(source.denominator, radix) != 1
    ):
        raise ValueError("paired radix source requires a pure nonzero period")
    limit = max_period if physical_cut is None else min(physical_cut, max_period)
    prefix, preperiod, denominator, boundary = radix_prefix_tail(source, radix, limit)
    if preperiod > max_period:
        raise BudgetExhausted("paired radix source period exceeds cap")
    # A phase needs the complete transient. Residue precision alone is
    # independent of that boundary for standalone source requests.
    if physical_cut is not None and physical_cut < preperiod:
        raise ValueError("cut must cover the preperiod")
    remainder = boundary
    period: list[int] = []
    period_value = 0
    reverse = 0
    place = 1
    if eventual and denominator == 1 and remainder == 0:
        # Termination itself authenticates the zero continuation: there is
        # no additional source digit to acquire beyond the transient cap.
        period.append(0)
        place = radix
    else:
        for _ in range(max_period - preperiod):
            digit, remainder = divmod(radix * remainder, denominator)
            period.append(digit)
            period_value = radix * period_value + digit
            reverse += place * digit
            place *= radix
            if remainder == boundary:
                break
        else:
            raise BudgetExhausted("paired radix source period exceeds cap")
    width = radix_width(whole, radix) if whole else 0
    fixed_width = width + preperiod
    reversed_prefix = reverse_fixed(prefix, radix, fixed_width) if fixed_width else 0
    if Fraction(period_value, place - 1) != source * radix**preperiod - prefix:
        raise ValueError("paired radix period differs from source")
    prefix_scale = radix**fixed_width
    lsf_source = Fraction(reversed_prefix) - Fraction(prefix_scale * reverse, place - 1)
    modulus = prefix_scale * place
    emitted_prefix = reversed_prefix + prefix_scale * reverse
    if (lsf_source.numerator - emitted_prefix * lsf_source.denominator) % modulus:
        raise ValueError("paired radix LSF stream differs from source")
    multiplied = forward_radix_residue(
        lsf_source,
        multiplier,
        radix,
        precision,
        max_state_bits=max_state_bits,
        max_work=max_work - source_work,
        allow_zero=eventual,
    )
    return PairedRationalRadixSource(
        source,
        radix,
        multiplier,
        width,
        tuple(period),
        preperiod,
        lsf_source,
        multiplied,
        source_work + multiplied.work_used,
    )


@dataclass(frozen=True, slots=True)
class PairedRationalPhysicalCut:
    """One exact marked cut and its phase-indexed first-action limit."""

    source: PairedRationalRadixSource
    cut: int
    phase: int
    first_value: Fraction
    first_width: int
    phase_limit: Fraction
    correction: Fraction
    approach: Literal["below", "exact", "above"]
    work_used: int


def paired_rational_physical_cut(
    source: Fraction,
    radix: int,
    multiplier: int,
    cut: int,
    *,
    max_period: int,
    max_state_bits: int,
    max_work: int,
    eventual: bool = False,
) -> PairedRationalPhysicalCut:
    """Issue a physical first-action cut without canonicalizing its side.

    The source's whole part keeps its minimal fixed width, including zero
    fractional cut digits. The cut is a concrete count, not a phase-only
    assertion about the widths of future cuts.
    """
    max_period = _check_paired_request(
        source, radix, multiplier, max_period, max_state_bits, max_work
    )
    cut = require_integer(cut, "paired radix physical cut", 1)
    source_bits = max(1, source.numerator.bit_length(), source.denominator.bit_length())
    bits = (
        (source_bits + max_period + cut + 1) * radix.bit_length()
        + multiplier.bit_length()
        + 2
    )
    if 4 * bits > max_state_bits:
        raise BudgetExhausted("paired radix physical state cap exceeded")
    cut_work = 16 * (source_bits + max_period + cut + 1) * (bits + 1) ** 2
    if cut_work > max_work:
        raise BudgetExhausted("paired radix physical work cap exceeded")
    issued = paired_rational_radix_source(
        source,
        radix,
        multiplier,
        cut,
        max_period=max_period,
        max_state_bits=max_state_bits,
        max_work=max_work - cut_work,
        eventual=eventual,
        physical_cut=cut,
    )
    period = issued.period
    # Once the transient is past, each omitted whole period cancels
    # between the rotated limit and the signed correction. The issuer
    # has already verified a complete return within max_period.
    phase = (cut - issued.preperiod) % len(period)
    rotated = tuple(reversed(period[:phase])) + tuple(reversed(period[phase:]))
    phase_digits = 0
    for digit in rotated:
        phase_digits = radix * phase_digits + digit
    phase_value = Fraction(phase_digits, radix ** len(rotated) - 1)
    marker = radix**issued.integer_width
    phase_limit = multiplier * marker * phase_value
    correction = multiplier * issued.lsf_source
    first_value = phase_limit + correction / radix**cut
    if first_value < 0:
        raise ArithmeticError("paired radix physical cut is negative")
    extent = first_value.numerator // first_value.denominator
    width = radix_width(extent, radix) if extent else 0
    approach: Literal["below", "exact", "above"]
    approach = "below" if correction < 0 else "above" if correction > 0 else "exact"
    return PairedRationalPhysicalCut(
        issued,
        cut,
        phase,
        first_value,
        width,
        phase_limit,
        correction,
        approach,
        issued.work_used + cut_work,
    )


@dataclass(frozen=True, slots=True)
class PairedRationalSecondCut:
    """A first-width-guarded second cut and its source-derived bracket."""

    first: PairedRationalPhysicalCut
    precision: int
    low_zero_digits: int
    value: Fraction
    lower: Fraction
    upper: Fraction
    endpoint: Fraction | None
    endpoint_side: Literal["lower", "upper", "unresolved"]
    work_used: int


def paired_rational_second_cut(
    source: Fraction,
    radix: int,
    multiplier: int,
    cut: int,
    precision: int,
    *,
    max_period: int,
    max_state_bits: int,
    max_work: int,
    eventual: bool = False,
) -> PairedRationalSecondCut:
    """Bind the literal second cut and bracket to the retained original scale.

    The first-step integer width must already match the eventual width for
    this phase. Explicit eventual mode permits a stable zero integer width.
    All fractional positions are retained, even for a zero residue.
    """
    max_period = _check_paired_request(
        source, radix, multiplier, max_period, max_state_bits, max_work
    )
    cut = require_integer(cut, "paired radix physical cut", 1)
    precision = require_integer(precision, "paired radix precision", 1, cut)
    bits = (
        cut
        + max_period
        + source.numerator.bit_length()
        + source.denominator.bit_length()
        + 2
    ) * radix.bit_length()
    bits += multiplier.bit_length() + 2
    if 4 * bits > max_state_bits:
        raise BudgetExhausted("paired radix second state cap exceeded")
    second_work = 32 * (cut + max_period + bits + 1) * (bits + 1) ** 2
    if second_work > max_work:
        raise BudgetExhausted("paired radix second work cap exceeded")
    first = paired_rational_physical_cut(
        source,
        radix,
        multiplier,
        cut,
        max_period=max_period,
        max_state_bits=max_state_bits,
        max_work=max_work - second_work,
        eventual=eventual,
    )
    eventual_extent = first.phase_limit.numerator // first.phase_limit.denominator
    if (
        first.approach == "below"
        and first.phase_limit.denominator == 1
        and eventual_extent > 0
    ):
        eventual_extent -= 1
    eventual_width = radix_width(eventual_extent, radix) if eventual_extent else 0
    if first.first_width != eventual_width or (not eventual and first.first_width == 0):
        raise ValueError("paired radix first width is not stable for this phase")
    issued_residue = first.source.multiplied
    prefix_modulus = radix**precision
    low = issued_residue.residue % prefix_modulus
    if low == 0 and not eventual:
        raise ValueError("forward radix residue is zero or unresolved")
    quotient = (
        issued_residue.quotient * radix ** (cut - precision)
        + (issued_residue.residue - low) // prefix_modulus
    )
    scale = radix**cut
    raw = first.first_value * scale
    if raw.denominator != 1:
        raise ArithmeticError("paired radix first cut lost its integer marker")
    integer = raw.numerator
    if integer % prefix_modulus != low:
        raise ValueError("paired radix first cut disagrees with source residue")
    reflected = reverse_fixed(low, radix, precision)
    zeros = precision if not low else 0
    while low and low % radix == 0:
        low //= radix
        zeros += 1
    unit = Fraction(multiplier * radix**first.first_width, prefix_modulus)
    lower = reflected * unit
    upper = (reflected + 1) * unit
    value = Fraction(
        multiplier * reverse_fixed(integer, radix, first.first_width + cut), scale
    )
    if not lower <= value < upper:
        raise ArithmeticError("paired radix second cut escaped its bracket")
    endpoint: Fraction | None = None
    side: Literal["lower", "upper", "unresolved"] = "unresolved"
    if quotient == 0:
        endpoint, side = lower, "lower"
    elif quotient == -1:
        endpoint, side = upper, "upper"
    if eventual and endpoint == value:
        lower = upper = value
    return PairedRationalSecondCut(
        first,
        precision,
        zeros,
        value,
        lower,
        upper,
        endpoint,
        side,
        first.work_used + second_work,
    )


@dataclass(frozen=True, slots=True)
class PairedRationalCFSource:
    """Reissue a bounded physical two-step bracket for the shared CF reader.

    The bracket concerns the specified cut and its guarded phase limit; it
    does not authorize canonical reanchoring or other physical phases.
    """

    source: Fraction
    radix: int
    multiplier: int
    cut: int
    max_period: int
    max_state_bits: int
    max_work: int
    eventual: bool = False

    def issue(self, source_digits: int) -> PairedRationalSecondCut:
        """Issue one source-bound cut, including its physical endpoint side."""
        return paired_rational_second_cut(
            self.source,
            self.radix,
            self.multiplier,
            self.cut,
            source_digits,
            max_period=self.max_period,
            max_state_bits=self.max_state_bits,
            max_work=self.max_work,
            eventual=self.eventual,
        )

    def bracket(self, source_digits: int) -> tuple[Fraction, Fraction]:
        issued = self.issue(source_digits)
        return issued.lower, issued.upper
