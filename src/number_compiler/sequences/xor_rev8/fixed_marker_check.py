"""Validate the bounded fixed-marker witness against its exact source."""

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields import certified_real
from number_compiler.arithmetic.fields.certified_floor_cache import (
    cached_certified_floor,
)
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.arithmetic.fields.certified_real import (
    CertifiedReal,
    certified_scaled_floor,
    source_bits,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import radix_window
from number_compiler.sequences.double_reverse.radix_window import (
    RootSeed,
    estimate_root_work,
    estimate_source_work,
    exact_root,
)
from number_compiler.sequences.double_reverse.rational import radix_scale, scale_product
from number_compiler.sequences.xor_rev8.issued_cut import bounded_power


@dataclass(frozen=True, slots=True)
class FixedMarkerWitness:
    """Lists in source order; no witness field is trusted by the checker."""

    whole_lsd: tuple[int, ...]
    fraction_msd: tuple[int, ...]
    first_product_lsd: tuple[int, ...]
    lower_prefix_msd: tuple[int, ...]
    band_pairs: tuple[tuple[int, int], ...]
    output: tuple[int, ...]
    incoming: int


class RootCanonicalityCheck:
    """One query's successfully checked source canonicality, never a band result."""

    __slots__ = (
        "_source",
        "_radicand",
        "_degree",
        "_bits",
        "_checker",
        "_integer_root",
        "_isqrt",
        "_checked",
    )

    def __init__(self, source: RootSeed, max_state_bits: int) -> None:
        self._source = source
        self._radicand = source.radicand
        self._degree = source.degree
        self._bits = max_state_bits
        self._checker = exact_root
        self._integer_root = radix_window.integer_root
        self._isqrt = getattr(radix_window, "isqrt", None)
        self._checked = False

    def check(self, source: RootSeed, max_state_bits: int) -> None:
        if (
            source is not self._source
            or source.radicand != self._radicand
            or source.degree != self._degree
            or max_state_bits != self._bits
            or exact_root is not self._checker
            or radix_window.integer_root is not self._integer_root
            or getattr(radix_window, "isqrt", None) is not self._isqrt
        ):
            raise ValueError("fixed-marker root canonicality binding changed")
        if not self._checked:
            if (
                self._checker(
                    source.radicand, source.degree, max_state_bits, label="xor-octal"
                )
                is not None
            ):
                raise ValueError(
                    "fixed-marker root witness must use the canonical rational source"
                )
            self._checked = True


class PiFloorCheck:
    """Per-query, independently issued Pi floors bound to one exact source."""

    __slots__ = ("_source", "_offset", "_bits", "_checker", "_producer", "_floors")

    def __init__(self, source: PiOffset, max_state_bits: int) -> None:
        self._source = source
        self._offset = source.offset
        self._bits = max_state_bits
        self._checker = certified_scaled_floor
        self._producer = getattr(certified_real, "pi_scaled_floor", None)
        self._floors: dict[int, tuple[int, int]] = {}

    def read(
        self,
        source: PiOffset,
        digits: int,
        max_state_bits: int,
        charge: Callable[[int], None],
    ) -> int:
        if (
            source is not self._source
            or source.offset != self._offset
            or max_state_bits != self._bits
            or certified_scaled_floor is not self._checker
            or getattr(certified_real, "pi_scaled_floor", None) is not self._producer
        ):
            raise ValueError("fixed-marker Pi floor binding changed")
        return cached_certified_floor(
            self._floors,
            digits,
            charge,
            lambda metered: self._checker(source, digits, max_state_bits, metered),
        )


def _checked_digit_sequence(digits: tuple[int, ...]) -> bool:
    return all(type(digit) is int and 0 <= digit < 8 for digit in digits)


def _append_octet(value: int, digit: int, max_state_bits: int) -> int:
    scaled = scale_product(value, 8, max_state_bits, label="xor-octal")
    if (
        digit
        and scaled.bit_length() >= max_state_bits
        and scaled > ((1 << max_state_bits) - 1) - digit
    ):
        raise BudgetExhausted("xor-octal source prefix exceeds --max-state-bits")
    return scaled + digit


def validate_fixed_marker_request(
    multiplier: int, start: int, count: int, max_state_bits: int, max_tail_digits: int
) -> None:
    """Validate the fixed-marker request at both issue and check boundaries."""
    if type(multiplier) is not int or multiplier not in (2, 3):
        raise ValueError("octal XOR multiplier must be 2 or 3")
    require_integer(start, "octal exponent start", -4096, 4096)
    require_integer(count, "digit band count", 1, 128)
    require_integer(max_state_bits, "maximum state bits", 1)
    require_integer(max_tail_digits, "lower-tail digit limit", 1, 512)


def check_fixed_marker_witness(
    source: Fraction | RootSeed | CertifiedReal,
    multiplier: int,
    start: int,
    count: int,
    witness: FixedMarkerWitness,
    *,
    max_state_bits: int,
    max_tail_digits: int,
    charge: Callable[[int], None],
    _pi_cost_observer: Callable[[int, int], None] | None = None,
    _root_canonicality: RootCanonicalityCheck | None = None,
    _pi_floor: PiFloorCheck | None = None,
) -> int | None:
    """Check the full witness and return the verified carry at ``start``.

    A negative or uncovered start has no corresponding carry.  The result is
    published only after every source, seam and output check has succeeded.
    """
    validate_fixed_marker_request(
        multiplier, start, count, max_state_bits, max_tail_digits
    )
    if type(witness) is not FixedMarkerWitness:
        raise TypeError("fixed-marker witness type is invalid")
    if type(source) is Fraction:
        if source < 0 or source.denominator == 1:
            raise ValueError("fixed-marker source must be nonnegative and noninteger")
        source_size = max(
            source.numerator.bit_length(), source.denominator.bit_length()
        )
    elif isinstance(source, CertifiedReal):
        source_size = source_bits(source)
    elif type(source) is RootSeed:
        if type(source.radicand) is not Fraction or source.radicand < 0:
            raise ValueError("root source must be a nonnegative exact fraction")
        require_integer(source.degree, "root degree", 1, 64)
        source_size = max(
            source.radicand.numerator.bit_length(),
            source.radicand.denominator.bit_length(),
        )
    else:
        raise TypeError("fixed-marker witness requires an exact source")
    if source_size > max_state_bits:
        raise BudgetExhausted("fixed-marker source exceeds state budget")
    if isinstance(source, RootSeed):
        charge(
            estimate_root_work(source.radicand.numerator.bit_length(), source.degree)
            + estimate_root_work(
                source.radicand.denominator.bit_length(), source.degree
            )
        )
        if _root_canonicality is not None:
            if type(_root_canonicality) is not RootCanonicalityCheck:
                raise TypeError("invalid fixed-marker root canonicality owner")
            _root_canonicality.check(source, max_state_bits)
        elif (
            exact_root(
                source.radicand, source.degree, max_state_bits, label="xor-octal"
            )
            is not None
        ):
            raise ValueError(
                "fixed-marker root witness must use the canonical rational source"
            )
    whole = witness.whole_lsd
    fraction = witness.fraction_msd
    product = witness.first_product_lsd
    lower = witness.lower_prefix_msd
    pairs = witness.band_pairs
    output = witness.output
    if (
        any(
            type(field) is not tuple
            for field in (whole, fraction, product, lower, pairs, output)
        )
        or type(witness.incoming) is not int
        or not 0 <= witness.incoming < multiplier
        or not 1 <= len(lower) <= max_tail_digits
        or len(pairs) != count
        or len(output) != count
        or len(fraction) > 4096
        or len(product) > 8192
        or len(whole) > 4096
    ):
        raise ValueError("fixed-marker witness has malformed or noncanonical fields")
    charge(len(whole) + len(fraction) + len(product) + len(lower) + 4 * count + 1)
    if (
        not all(
            _checked_digit_sequence(d)
            for d in (whole, fraction, product, lower, output)
        )
        or any(
            type(pair) is not tuple
            or len(pair) != 2
            or not _checked_digit_sequence(pair)
            for pair in pairs
        )
        or (whole and whole[-1] == 0)
    ):
        raise ValueError("fixed-marker witness has malformed or noncanonical fields")
    encoded = 0
    for digit in reversed(whole):
        encoded = _append_octet(encoded, digit, max_state_bits)
    for digit in fraction:
        encoded = _append_octet(encoded, digit, max_state_bits)
    # Check the list-to-integer representation independently in reverse order.
    # This is bounded by the already admitted digit counts; it does not prove
    # the HOL floor-to-source-digit lemma.
    charge(len(fraction) + len(whole))
    remaining = encoded
    for digit in reversed(fraction):
        remaining, decoded = divmod(remaining, 8)
        if decoded != digit:
            raise ValueError("fixed-marker witness fractional encoding mismatch")
    for digit in whole:
        remaining, decoded = divmod(remaining, 8)
        if decoded != digit:
            raise ValueError("fixed-marker witness integer encoding mismatch")
    if remaining:
        raise ValueError("fixed-marker witness encoding has an unbound prefix")
    k = len(fraction)
    if isinstance(source, Fraction):
        charge((k + 1) * (source.denominator.bit_length() + 8))
        scale = radix_scale(8, k, max_state_bits, label="xor-octal")
        target = scale_product(
            source.numerator, scale, max_state_bits, label="xor-octal"
        )
        lower_value = scale_product(
            encoded, source.denominator, max_state_bits, label="xor-octal"
        )
        if not 0 <= target - lower_value < source.denominator:
            raise ValueError("fixed-marker witness source prefix mismatch")
    elif isinstance(source, CertifiedReal):
        pi_cost = 0

        def charge_pi(units: int) -> None:
            nonlocal pi_cost
            charge(units)
            pi_cost += units

        if _pi_floor is not None:
            if type(_pi_floor) is not PiFloorCheck or type(source) is not PiOffset:
                raise TypeError("invalid fixed-marker Pi floor owner")
            expected_floor = _pi_floor.read(source, k, max_state_bits, charge_pi)
        else:
            expected_floor = certified_scaled_floor(
                source, k, max_state_bits, charge_pi
            )
        if expected_floor != encoded:
            label = "pi" if isinstance(source, PiOffset) else "real source"
            raise ValueError(f"fixed-marker witness {label} prefix mismatch")
        if _pi_cost_observer is not None:
            _pi_cost_observer(k, pi_cost)
    else:
        charge(3 * estimate_source_work(source.radicand, source.degree, k, 8))
        scale = radix_scale(8, k * source.degree, max_state_bits, label="xor-octal")
        target = scale_product(
            source.radicand.numerator, scale, max_state_bits, label="xor-octal"
        )
        low = scale_product(
            bounded_power(encoded, source.degree, max_state_bits),
            source.radicand.denominator,
            max_state_bits,
            label="xor-octal",
        )
        high = scale_product(
            bounded_power(encoded + 1, source.degree, max_state_bits),
            source.radicand.denominator,
            max_state_bits,
            label="xor-octal",
        )
        if not low <= target < high:
            raise ValueError("fixed-marker witness root bracket mismatch")
    width = len(whole)
    carry = 0
    start_carry: int | None = 0 if start == 0 else None
    for position, observed in enumerate(product):
        if position < width:
            digit = whole[width - 1 - position]
        elif position - width < k:
            digit = fraction[position - width]
        else:
            raise ValueError("fixed-marker witness lacks source digits")
        carry, expected = divmod(multiplier * digit + carry, 8)
        if observed != expected:
            raise ValueError("fixed-marker witness first product mismatch")
        if position + 1 == start:
            start_carry = carry

    def first(exponent: int) -> int:
        if exponent < 0:
            i = -exponent - 1
            if i >= k:
                raise ValueError("fixed-marker witness lacks fractional digits")
            return fraction[i]
        if exponent >= len(product):
            raise ValueError("fixed-marker witness lacks first product digits")
        digit = whole[exponent] if exponent < width else 0
        return digit ^ product[exponent]

    def reflected(exponent: int) -> int:
        return first(width - 1 - exponent)

    denominator = 1
    encoded_prefix = 0
    for index, digit in enumerate(lower, start=1):
        if digit != reflected(start - index):
            raise ValueError("fixed-marker witness lower prefix mismatch")
        denominator = scale_product(denominator, 8, max_state_bits, label="xor-octal")
        encoded_prefix = _append_octet(encoded_prefix, digit, max_state_bits)
    low = (
        scale_product(multiplier, encoded_prefix, max_state_bits, label="xor-octal")
        // denominator
    )
    high = (
        scale_product(multiplier, encoded_prefix + 1, max_state_bits, label="xor-octal")
        // denominator
    )
    if low != high or low != witness.incoming:
        raise ValueError("fixed-marker witness carry interval mismatch")
    carry = low
    for index, pair in enumerate(pairs):
        position = start + index
        expected_pair = (first(position), reflected(position))
        if pair != expected_pair:
            raise ValueError("fixed-marker witness band source mismatch")
        carry, digit = divmod(multiplier * pair[1] + carry, 8)
        if output[index] != pair[0] ^ digit:
            raise ValueError("fixed-marker witness output mismatch")
    return start_carry
