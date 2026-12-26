"""Bounded digit bands in the fixed-marker two-sheet octal XOR extension."""

from dataclasses import dataclass
from fractions import Fraction

from number_compiler.arithmetic.carry.octal_word import octal_scalar_step
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.certified_real import (
    AffineRoot,
    CertifiedReal,
    EOffset,
    certified_scaled_floor,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import (
    RootSeed,
    estimate_root_work,
    estimate_source_work,
    exact_root,
    integer_root,
)
from number_compiler.sequences.double_reverse.rational import (
    radix_factors,
    radix_scale,
    scale_product,
)
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    FixedMarkerWitness,
    check_fixed_marker_witness,
    validate_fixed_marker_request,
)
from number_compiler.sequences.xor_rev8.fixed_marker_native import (
    native_marker_response,
)
from number_compiler.sequences.xor_rev8.fixed_marker_source import (
    CheckedMarkerView,
    FixedMarkerSourceCache,
    marker_whole_digits,
)
from number_compiler.sequences.xor_rev8.issued_cut import bounded_power


@dataclass(frozen=True, slots=True)
class FixedMarkerBand:
    """An exact bounded band; it does not assert finite high support."""

    integer_width: int
    start: int
    digits: tuple[int, ...]
    carry_refinement_digits: int
    zero_from_exponent: int | None = None


def closed_carry_interval(
    prefix: int, denominator: int, multiplier: int, *, max_state_bits: int | None = None
) -> tuple[int, int]:
    """Retain both closed tail endpoints, including an all-maximum side."""
    if max_state_bits is None:
        low_product, high_product = multiplier * prefix, multiplier * (prefix + 1)
    else:
        low_product = scale_product(
            multiplier, prefix, max_state_bits, label="xor-octal"
        )
        high_product = scale_product(
            multiplier, prefix + 1, max_state_bits, label="xor-octal"
        )
    return low_product // denominator, high_product // denominator


def checked_high_zero_from(
    start: int,
    multiplier: int,
    pairs: tuple[tuple[int, int], ...],
    output: tuple[int, ...],
) -> int | None:
    """Project synchronization from a source-checked ordered response.

    Both carry inlets are smaller than eight. For the same source digit,
    equality of the two output residues is therefore equivalent to equality
    of their inlets. Only the final outlets need recovery when no digit is zero.
    """
    try:
        return start + output.index(0)
    except ValueError:
        left, source_digit = pairs[-1]
        other = left ^ output[-1]
        scaled = multiplier * source_digit
        first = (scaled + (left - scaled) % 8) // 8
        second = (scaled + (other - scaled) % 8) // 8
        return start + len(output) if first == second else None


def fixed_marker_band(
    source: Fraction | RootSeed | CertifiedReal,
    multiplier: int,
    start: int,
    count: int,
    *,
    max_state_bits: int,
    max_work: int,
    max_tail_digits: int,
    certify_high: bool = False,
    allow_native: bool = True,
    _source_cache: FixedMarkerSourceCache | None = None,
) -> FixedMarkerBand:
    """Refine the lower carry only as far as the demanded band requires."""
    validate_fixed_marker_request(
        multiplier, start, count, max_state_bits, max_tail_digits
    )
    require_integer(max_work, "maximum fixed-marker work", 1)
    if type(certify_high) is not bool:
        raise TypeError("high-support selector must be boolean")
    if _source_cache is not None:
        if type(_source_cache) is not FixedMarkerSourceCache:
            raise TypeError("invalid fixed-marker source cache")
        _source_cache.validate(source, max_state_bits)
    root_anchor: int | None = None
    spent = 0

    def charge(units: int) -> None:
        nonlocal spent
        if units > max_work - spent:
            raise BudgetExhausted("fixed-marker source exceeds work budget")
        spent += units

    if type(source) is RootSeed:
        if type(source.radicand) is not Fraction or source.radicand < 0:
            raise ValueError("root source must be a nonnegative exact fraction")
        require_integer(source.degree, "root degree", 1, 64)
        if (
            max(
                source.radicand.numerator.bit_length(),
                source.radicand.denominator.bit_length(),
            )
            > max_state_bits
        ):
            raise BudgetExhausted("root source exceeds state budget")
        charge(
            estimate_root_work(source.radicand.numerator.bit_length(), source.degree)
            + estimate_root_work(
                source.radicand.denominator.bit_length(), source.degree
            )
        )
        if _source_cache is not None and _source_cache.root_whole is not None:
            perfect = None
        else:
            perfect = exact_root(
                source.radicand, source.degree, max_state_bits, label="xor-octal"
            )
        if perfect is not None:
            source = perfect
    if type(source) is Fraction:
        if source < 0:
            raise ValueError("fixed-marker source must be nonnegative")
        if source.denominator == 1:
            raise ValueError("integer sources use the dynamic-width XOR owner")
        if (
            max(source.numerator.bit_length(), source.denominator.bit_length())
            > max_state_bits
        ):
            raise BudgetExhausted("rational source exceeds state budget")
        if multiplier == 3:
            denominator_bits = source.denominator.bit_length()
            charge(denominator_bits * denominator_bits)
            prefix, residual = radix_factors(source.denominator, 8)
            if residual != 1:
                phase = (
                    scale_product(
                        source.numerator % source.denominator,
                        pow(8, prefix, source.denominator),
                        max_state_bits,
                        label="xor-octal",
                    )
                    % source.denominator
                )
                third, residue = divmod(source.denominator, 3)
                if residue == 0 and phase in (third, source.denominator - third):
                    raise ValueError(
                        "periodic 52/25 source needs an explicit two-sided phase contract"
                    )
        whole, remainder = divmod(source.numerator, source.denominator)
    elif isinstance(source, CertifiedReal):
        whole = (
            certified_scaled_floor(source, 0, max_state_bits, charge)
            if _source_cache is None
            else _source_cache.certified_floor(
                source, 0, charge, certified_scaled_floor
            )
        )
        remainder = 0
    elif type(source) is RootSeed:
        charge(
            estimate_root_work(source.radicand.numerator.bit_length(), source.degree)
        )
        if _source_cache is not None and _source_cache.root_whole is not None:
            whole = _source_cache.root_whole
        else:
            whole = integer_root(
                source.radicand.numerator // source.radicand.denominator, source.degree
            )
        root_anchor = whole
        remainder = 0
    else:
        raise TypeError(
            "fixed-marker source must be Fraction, RootSeed or CertifiedReal"
        )
    whole_value = whole
    whole_width = (whole.bit_length() + 2) // 3
    if whole_width > 4096:
        raise BudgetExhausted("fixed-marker integer width exceeds 4096 digits")
    charge(whole_width * (whole.bit_length() + 1))
    whole_digits: list[int] = []
    if _source_cache is not None and _source_cache.whole_digits is not None:
        whole_digits.extend(_source_cache.whole_digits)
    else:
        whole_digits.extend(marker_whole_digits(whole, divmod))
        if _source_cache is not None:
            _source_cache.whole_digits = tuple(whole_digits)
    width = len(whole_digits)
    fraction_digits: list[int] = []

    def decode_fraction(encoded: int, count: int) -> tuple[int, list[int]]:
        digits = [0] * count
        for index in range(count - 1, -1, -1):
            encoded, digits[index] = divmod(encoded, 8)
        return encoded, digits

    def ensure_fraction(count_needed: int) -> None:
        nonlocal remainder, fraction_digits
        if count_needed <= len(fraction_digits):
            return
        if count_needed > 4096 or 4 * count_needed > max_state_bits:
            raise BudgetExhausted(
                "fixed-marker dependency source exceeds its width budget"
            )
        if isinstance(source, Fraction):
            charge(
                (count_needed - len(fraction_digits))
                * (source.denominator.bit_length() + 8)
            )
            fraction_target = (
                fraction_digits
                if _source_cache is None
                else _source_cache.fractional_digits
            )
            tail = (
                remainder
                if _source_cache is None or _source_cache.rational_remainder is None
                else _source_cache.rational_remainder
            )
            while len(fraction_target) < count_needed:
                scaled = scale_product(tail, 8, max_state_bits, label="xor-octal")
                digit, tail = divmod(scaled, source.denominator)
                fraction_target.append(digit)
            if _source_cache is None:
                remainder = tail
            else:
                _source_cache.rational_remainder = tail
                fraction_digits.extend(
                    fraction_target[len(fraction_digits) : count_needed]
                )
            return
        # Irrational prefixes grow on demand and must extend prior digits.
        target_count = max(count_needed, min(4096, max(8, 2 * len(fraction_digits))))
        # Squared scales and factorial intermediates can exceed the state
        # budget for a speculative prefix even when the demand itself fits.
        if (
            isinstance(source, (AffineRoot, EOffset))
            or 4 * target_count > max_state_bits
        ):
            target_count = count_needed
        if isinstance(source, CertifiedReal):
            encoded = (
                certified_scaled_floor(source, target_count, max_state_bits, charge)
                if _source_cache is None
                else _source_cache.certified_floor(
                    source, target_count, charge, certified_scaled_floor
                )
            )
            if (
                _source_cache is not None
                and target_count in _source_cache.decoded_targets
            ):
                extended = _source_cache.fractional_digits[:target_count]
                encoded = whole_value
            else:
                encoded, extended = decode_fraction(encoded, target_count)
            if (
                encoded != whole_value
                or extended[: len(fraction_digits)] != fraction_digits
            ):
                raise ValueError("certified digit source changed a committed prefix")
            if _source_cache is not None:
                _source_cache.remember_digits(extended, target_count)
            fraction_digits = extended
            return
        charge(
            3 * estimate_source_work(source.radicand, source.degree, target_count, 8)
            + 8 * target_count
        )
        if _source_cache is not None and target_count in _source_cache.decoded_targets:
            extended = _source_cache.fractional_digits[:target_count]
            if extended[: len(fraction_digits)] != fraction_digits:
                raise ValueError("root digit source changed a committed prefix")
            fraction_digits = extended
            return
        scale = radix_scale(
            8, source.degree * target_count, max_state_bits, label="xor-octal"
        )
        target = scale_product(
            source.radicand.numerator, scale, max_state_bits, label="xor-octal"
        )
        encoded = integer_root(target // source.radicand.denominator, source.degree)
        lower = scale_product(
            bounded_power(encoded, source.degree, max_state_bits),
            source.radicand.denominator,
            max_state_bits,
            label="xor-octal",
        )
        upper = scale_product(
            bounded_power(encoded + 1, source.degree, max_state_bits),
            source.radicand.denominator,
            max_state_bits,
            label="xor-octal",
        )
        if not lower <= target < upper:
            raise ValueError("root digit source fails its exact integer bracket")
        encoded, extended = decode_fraction(encoded, target_count)
        if encoded != whole_value:
            raise ValueError("root source integer anchor changed")
        if extended[: len(fraction_digits)] != fraction_digits:
            raise ValueError("root digit source changed a committed prefix")
        if _source_cache is not None:
            _source_cache.remember_digits(extended, target_count)
        fraction_digits = extended

    first_product: list[int] = []
    first_carry = 0

    def first_product_digit(index: int) -> int:
        nonlocal first_carry
        while len(first_product) <= index:
            position = len(first_product)
            if position < width:
                digit = whole_digits[width - 1 - position]
            else:
                fraction_index = position - width
                ensure_fraction(fraction_index + 1)
                digit = fraction_digits[fraction_index]
            charge(1)
            first_carry, product_digit = divmod(multiplier * digit + first_carry, 8)
            first_product.append(product_digit)
        return first_product[index]

    def source_digit(exponent: int) -> int:
        if exponent >= width:
            return 0
        if exponent >= 0:
            return whole_digits[exponent]
        ensure_fraction(-exponent)
        return fraction_digits[-exponent - 1]

    def first_xor(exponent: int) -> int:
        if exponent < 0:
            return source_digit(exponent)
        digit = source_digit(exponent)
        # The committed first-product prefix is append-only for this query.
        if exponent < len(first_product):
            return digit ^ first_product[exponent]
        return digit ^ first_product_digit(exponent)

    def reflected_first(exponent: int) -> int:
        return first_xor(width - 1 - exponent)

    prefix = 0
    denominator = 1
    incoming = None
    lower_prefix: list[int] = []
    used = 0
    for used in range(1, max_tail_digits + 1):
        charge(denominator.bit_length() + 1)
        next_denominator = scale_product(
            denominator, 8, max_state_bits, label="xor-octal"
        )
        digit = reflected_first(start - used)
        lower_prefix.append(digit)
        prefix = 8 * prefix + digit
        denominator = next_denominator
        lower, upper = closed_carry_interval(
            prefix, denominator, multiplier, max_state_bits=max_state_bits
        )
        if lower == upper:
            incoming = lower
            break
    if incoming is None:
        raise BudgetExhausted(
            "fixed-marker lower carry is ambiguous within the tail budget"
        )
    initial_carry = incoming
    pairs: list[tuple[int, int]] = []
    for position in range(start, start + count):
        charge(1)
        pairs.append((first_xor(position), reflected_first(position)))
    output = (
        native_marker_response(pairs, multiplier, incoming) if allow_native else None
    )
    if output is None:
        output = list[int]()
        for left, right in pairs:
            incoming, digit = octal_scalar_step(left, right, multiplier, incoming)
            output.append(digit)
    charge(
        len(whole_digits) + len(fraction_digits) + len(first_product) + used + 2 * count
    )
    witness = FixedMarkerWitness(
        tuple(whole_digits),
        tuple(fraction_digits),
        tuple(first_product),
        tuple(lower_prefix),
        tuple(pairs),
        tuple(output),
        initial_carry,
    )
    checked_start_carry = check_fixed_marker_witness(
        source,
        multiplier,
        start,
        count,
        witness,
        max_state_bits=max_state_bits,
        max_tail_digits=max_tail_digits,
        charge=charge,
    )
    zero_from = None
    if certify_high:
        if start < width:
            raise ValueError("high-support check must start above the integer marker")
        charge(start + count + 1)
        if type(checked_start_carry) is not int or not (
            0 <= checked_start_carry < multiplier
        ):
            raise ValueError("high-support prefix carry was not checked")
        zero_from = checked_high_zero_from(
            start, multiplier, witness.band_pairs, witness.output
        )
    if _source_cache is not None:
        if type(source) is RootSeed:
            _source_cache.root_whole = root_anchor
        _source_cache.last_checked = CheckedMarkerView(
            source, max_state_bits, multiplier, start, count, spent, witness
        )
    return FixedMarkerBand(width, start, witness.output, used, zero_from)
