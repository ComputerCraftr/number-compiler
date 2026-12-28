"""Exact closed periodic fractional output for a fixed octal XOR source."""

from fractions import Fraction

from number_compiler.arithmetic.carry.octal_word import octal_period_fixed_carries
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.xor_rev8.fixed_marker_band import fixed_marker_band
from number_compiler.sequences.xor_rev8.fixed_marker_source import (
    FixedMarkerSourceCache,
    marker_whole_digits,
)


def periodic_fraction(
    source: Fraction,
    multiplier: int,
    *,
    max_state_bits: int,
    max_work: int,
    max_tail_digits: int,
    _source_cache: FixedMarkerSourceCache | None = None,
) -> Fraction:
    """Authenticate one finite return and its uniquely closed ordered carry.

    The checked finite witness independently compares the entire preperiod and
    period. A repeated (source remainder, first-product carry) transports both
    input faces; a unique fixed carry around the reversed period closes the
    infinite lower tail. No finite prefix alone establishes the return.
    """
    if type(source) is not Fraction or source < 0 or source.denominator == 1:
        raise ValueError(
            "periodic XOR source must be a noninteger nonnegative fraction"
        )
    if type(multiplier) is not int or multiplier not in (2, 3):
        raise ValueError("octal XOR multiplier must be 2 or 3")
    require_integer(max_state_bits, "maximum state bits", 1)
    require_integer(max_work, "maximum periodic XOR work", 1)
    require_integer(max_tail_digits, "lower-tail digit limit", 1, 512)
    p, q = source.numerator, source.denominator
    if max(p.bit_length(), q.bit_length()) > max_state_bits:
        raise BudgetExhausted("periodic XOR source exceeds state budget")
    if q.bit_length() + 3 > max_state_bits:
        raise BudgetExhausted("periodic XOR scaled remainder exceeds state budget")
    budget = max_work // 2
    spent = 0

    def charge(units: int) -> None:
        nonlocal spent
        if units > budget - spent:
            raise BudgetExhausted("periodic XOR return exceeds work budget")
        spent += units

    charge((p.bit_length() + 1) * (q.bit_length() + 1))
    whole, remainder = divmod(p, q)
    charge((whole.bit_length() + 1) ** 2)
    word = marker_whole_digits(whole)
    carry = 0
    for digit in reversed(word):
        charge(1)
        carry, _ = divmod(multiplier * digit + carry, 8)
    seen: dict[tuple[int, int], int] = {}
    left: list[int] = []
    right: list[int] = []
    while (remainder, carry) not in seen:
        if len(left) >= 128:
            raise BudgetExhausted("periodic XOR return exceeds finite band limit")
        charge(q.bit_length() + 5)
        seen[(remainder, carry)] = len(left)
        digit, remainder = divmod(8 * remainder, q)
        carry, product = divmod(multiplier * digit + carry, 8)
        left.append(digit)
        right.append(product)
    start = seen[(remainder, carry)]
    period = len(left) - start
    charge(multiplier * period + len(left))
    # Packing amortizes only for a sufficiently long checked period. The
    # fallback keeps short words and underfunded intermediates unchanged.
    minimum = 32 if multiplier == 2 else 8
    fixed = (
        octal_period_fixed_carries(right, start, multiplier, max_state_bits)
        if period >= minimum
        else None
    )
    if fixed is None:
        fallback: list[int] = []
        for inlet in range(multiplier):
            state = inlet
            for digit in reversed(right[start:]):
                state = (multiplier * digit + state) // 8
            if state == inlet:
                fallback.append(inlet)
        fixed = tuple(fallback)
    if len(fixed) != 1:
        raise ValueError("periodic XOR lower carry is ambiguous")
    inlet = fixed[0]
    out = [0] * len(left)
    for i in range(len(left) - 1, -1, -1):
        inlet, product = divmod(multiplier * right[i] + inlet, 8)
        out[i] = left[i] ^ product
    if 3 * len(left) + 1 > max_state_bits:
        raise BudgetExhausted("periodic XOR output exceeds state budget")
    charge(4 * (3 * len(left) + 1) ** 2)
    # The source loop already issued this exact prefix and its terminal
    # remainder.  Keep the handoff local until the independent witness has
    # succeeded, so a refusal cannot publish a partial external cache.
    issued = None
    if len(left) > 2:
        issued = FixedMarkerSourceCache(source, max_state_bits)
        issued.fractional_digits = left
        issued.rational_remainder = remainder
        issued.whole_digits = word
    checked = fixed_marker_band(
        source,
        multiplier,
        -len(out),
        len(out),
        max_state_bits=max_state_bits,
        max_work=max_work - budget,
        max_tail_digits=max_tail_digits,
        allow_native=False,
        _source_cache=issued,
    )
    if checked.digits != tuple(reversed(out)):
        raise ValueError("periodic XOR output witness differs")
    if _source_cache is not None:
        _source_cache.validate(source, max_state_bits)
        if (
            _source_cache.fractional_digits
            or _source_cache.rational_remainder is not None
            or _source_cache.whole_digits is not None
            or _source_cache.last_checked is not None
        ):
            raise ValueError("periodic XOR source cache must be fresh")
        # Transfer the already charged source digits, rather than copying a
        # second occurrence-sized prefix. Each consumer still checks its own
        # witness and pays its full per-read logical charge.
        _source_cache.fractional_digits = (
            left if issued is None else issued.fractional_digits
        )
        _source_cache.rational_remainder = (
            remainder if issued is None else issued.rational_remainder
        )
        _source_cache.whole_digits = word
    return periodic_value(tuple(out), start)


def periodic_value(digits: tuple[int, ...], start: int) -> Fraction:
    """Decode checked digits with an explicit nonempty period, including all-7."""
    if (
        type(digits) is not tuple
        or type(start) is not int
        or not 0 <= start < len(digits) <= 128
        or any(type(digit) is not int or not 0 <= digit < 8 for digit in digits)
    ):
        raise ValueError("invalid periodic XOR digits")
    prefix = 0
    for digit in digits[:start]:
        prefix = 8 * prefix + digit
    cycle = 0
    for digit in digits[start:]:
        cycle = 8 * cycle + digit
    power = 8 ** (len(digits) - start) - 1
    return Fraction(prefix * power + cycle, 8**start * power)
