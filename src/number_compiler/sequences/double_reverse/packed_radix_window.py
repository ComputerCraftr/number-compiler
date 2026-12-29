"""Independent byte-lane check of bounded ordered radix windows."""

from number_compiler.arithmetic.carry.ordered_radix_response import (
    packed_radix_work as packed_radix_work,
)


def _thresholds(value: int, scale: int, multiplier: int, lanes: int, high: int) -> int:
    marked = value | high
    total = 0
    for level in range(1, multiplier):
        total += ((marked - level * scale * lanes) & high) >> 7
    return total


def packed_radix_window(
    digits: bytes, radix: int, multiplier: int, pairs: int
) -> bytes:
    """Apply the shared local law in independent byte lanes, cropping each pair.

    The admitted alphabet keeps every arithmetic digit below 128 per lane.
    Hence threshold subtraction uses the high lane bit without cross-lane
    borrow, and multiplication and addition cannot carry between lanes.
    """
    if (
        type(digits) is not bytes
        or type(radix) is not int
        or type(multiplier) is not int
        or type(pairs) is not int
        or not 2 <= radix <= 14
        or not 2 <= multiplier <= 5
        or radix % multiplier
        or multiplier * radix - 1 >= 128
        or pairs < 1
        or len(digits) <= 2 * pairs
        or any(digit >= radix for digit in digits)
    ):
        raise ValueError("invalid packed radix window")
    word = int.from_bytes(digits, "big")
    width = len(digits)
    # Cropping the low lanes below retains the next row's exact lane mask.
    # Build the initial mask once; the existing work reservation stays intact.
    lanes = ((1 << (8 * width)) - 1) // 255
    for _ in range(pairs):
        high = lanes << 7

        carry = _thresholds(word, radix // multiplier, multiplier, lanes, high)
        reduced = multiplier * word - radix * carry
        width -= 2
        mask = (1 << (8 * width)) - 1
        middle = (reduced >> 8) & mask
        right = reduced & mask
        left_carry = (carry >> 16) & mask
        middle_carry = (carry >> 8) & mask
        lanes &= mask
        high = lanes << 7
        first = multiplier * (middle + left_carry)
        second = multiplier * (right + middle_carry)
        result = first + _thresholds(second, radix, multiplier, lanes, high)
        word = result - radix * _thresholds(result, radix, multiplier, lanes, high)
    return word.to_bytes(width, "big")
