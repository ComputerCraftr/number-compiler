"""Conditional two-tick high-prefix observer, not a permanent capture law."""

from dataclasses import dataclass, replace

from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety

MAX_PREFIX_DIGITS = 90


def _reverse_fixed(value: int, width: int) -> int:
    out = 0
    for _ in range(width):
        value, digit = divmod(value, 10)
        out = 10 * out + digit
    if value:
        raise ValueError("value exceeds its fixed width")
    return out


def decimal_width(value: int) -> int:
    if type(value) is not int or value < 0:
        raise ValueError("decimal width requires a nonnegative integer")
    if not value:
        return 1
    # Upper decimal estimate is corrected by exact integer comparisons.
    width = ((value.bit_length() - 1) * 30103) // 100000 + 1
    power = 10 ** (width - 1)
    while value < power:
        width -= 1
        power //= 10
    while value >= 10 * power:
        width += 1
        power *= 10
    return width


@dataclass(frozen=True, slots=True)
class PrefixGuardResult:
    width: int
    per_carry: tuple[int, int, int, int, int]
    first_border: int
    second_border: int
    border_widths: tuple[int, int, int, int, int]
    source_width: int | None = None
    first_width: int | None = None
    second_widths: tuple[int, int, int, int, int] | None = None
    initial_nonoverlap_clearance: int | None = None
    width_effect: PrefixSafety | None = None

    @property
    def exact_prefix(self) -> int | None:
        first = self.per_carry[0]
        return first if all(value == first for value in self.per_carry) else None


def prefix_transition(
    prefix: int, width: int, next_digit: int
) -> PrefixGuardResult | None:
    """Check all possible lower-side carry ports; no source is issued here."""
    if type(width) is not int or not 2 <= width <= MAX_PREFIX_DIGITS:
        raise ValueError("prefix width must be in 2..90")
    if type(prefix) is not int or not 10 ** (width - 1) <= prefix < 10**width:
        raise ValueError("prefix must have exactly the declared width")
    if type(next_digit) is not int or next_digit not in (0, 1):
        return None
    border = 5 * next_digit * 10**width + 5 * _reverse_fixed(prefix, width)
    if border >= 10 ** (width + 1):
        return None
    base = 5 * _reverse_fixed(border, width + 1)
    heads: list[int] = []
    widths: list[int] = []
    for carry in range(5):
        value = base + carry
        digits = decimal_width(value)
        if digits < width:
            return None
        heads.append(value // 10 ** (digits - width))
        widths.append(digits)
    a, b, c, d, e = heads
    wa, wb, wc, wd, we = widths
    return PrefixGuardResult(width, (a, b, c, d, e), border, base, (wa, wb, wc, wd, we))


def _trailing_decimal_zeros(source: int, length: int) -> int:
    # Binary search decimal divisibility; v2 is not a decimal width.
    low, high = 0, length
    while low < high:
        middle = (low + high + 1) // 2
        if source % 10**middle == 0:
            low = middle
        else:
            high = middle - 1
    return low


def prefix_width_effect(
    length: int, first_width: int, result: PrefixGuardResult
) -> tuple[tuple[int, int, int, int, int], PrefixSafety | None]:
    """Translate all five border widths and compose only a uniform effect."""
    a, b, c, d, e = (n + first_width - result.width - 1 for n in result.border_widths)
    second_widths = (a, b, c, d, e)
    safety = None
    if len(set(second_widths)) == 1:
        first_delta = first_width - length
        second_delta = a - first_width
        safety = PrefixSafety(first_delta, min(0, first_delta)).then(
            PrefixSafety(second_delta, min(0, second_delta))
        )
    return second_widths, safety


def guard_from_source_parts(
    length: int, width: int, high: int, trailing: int, leading_reversed: int
) -> PrefixGuardResult | None:
    """Apply the existing guard to independently authenticated source parts."""
    reversed_width = length - trailing
    if reversed_width < width + 1:
        return None
    first_width = reversed_width + int(leading_reversed >= 2)
    # The next source digit contributes its parity to the first low face.
    result = prefix_transition(high // 10, width, (high % 10) % 2)
    if result is None:
        return None
    second_widths, safety = prefix_width_effect(length, first_width, result)
    return replace(
        result,
        source_width=length,
        first_width=first_width,
        second_widths=second_widths,
        initial_nonoverlap_clearance=reversed_width - width - 1,
        width_effect=safety,
    )


def source_prefix_after_two(
    source: int, width: int, *, max_state_bits: int
) -> PrefixGuardResult | None:
    """Observe a prefix only when the finite source proves width/nonoverlap."""
    if type(source) is not int or source < 0:
        raise ValueError("source must be a nonnegative integer")
    if type(max_state_bits) is not int or max_state_bits < 1:
        raise ValueError("state-bit budget must be positive")
    if source.bit_length() > max_state_bits:
        raise ValueError("source exceeds state-bit budget")
    if type(width) is not int or not 2 <= width <= MAX_PREFIX_DIGITS:
        raise ValueError("prefix width must be in 2..90")
    length = decimal_width(source)
    # Each reflected multiplication grows the decimal width by at most one.
    # Refuse rather than bypass the owner's intermediate state-bit limit.
    if (3322 * (length + 2) + 999) // 1000 > max_state_bits:
        return None
    if length < width + 1:
        return None
    # If fewer than k+1 digits survive the first reversal, the physical
    # intermediate can be shorter than the required padded border.
    trailing = _trailing_decimal_zeros(source, length)
    reversed_width = length - trailing
    if reversed_width < width + 1:
        return None
    leading_reversed = (source // 10**trailing) % 10
    high = source // 10 ** (length - width - 1)
    return guard_from_source_parts(length, width, high, trailing, leading_reversed)
