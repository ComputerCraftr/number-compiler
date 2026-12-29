"""Ordered local radix response; callers own source and exterior admission."""

from dataclasses import dataclass, field

from number_compiler.arithmetic.contracts.input_validation import require_integer


def packed_radix_work(width: int, pairs: int, multiplier: int) -> int:
    """Reserve full-width lane arithmetic, conversions and scratch logically."""
    input_lanes = pairs * (width - pairs + 1)
    output_lanes = pairs * (width - pairs - 1)
    # Each threshold level has one mask product, subtraction, mask, shift
    # and accumulation. Include mask setup, remaining arithmetic, lane
    # shifts, conversions and fixed row overhead at their full bit widths.
    input_operations = 15 + 5 * (multiplier - 1)
    output_operations = 13 + 10 * (multiplier - 1)
    return (
        8 * (input_operations * input_lanes + output_operations * output_lanes)
        + 16 * width
        + 64 * pairs
    )


@dataclass(frozen=True, slots=True)
class OrderedRadixResponse:
    """A bounded radix action on checked digits and finite open windows."""

    radix: int
    multiplier: int
    carries: tuple[int, ...] = field(init=False, repr=False)

    def __post_init__(self) -> None:
        require_integer(self.radix, "radix", 2, 256)
        require_integer(self.multiplier, "multiplier", 1, self.radix)
        if self.radix % self.multiplier:
            raise ValueError("multiplier must divide the radix")
        divisor = self.radix // self.multiplier
        object.__setattr__(
            self, "carries", tuple(i // divisor for i in range(self.radix))
        )

    def open_window(self, digits: bytes | bytearray) -> bytearray:
        """Return only interior outputs; neither exterior digit is invented."""
        if type(digits) not in (bytes, bytearray):
            raise TypeError("radix window must be bytes or bytearray")
        if len(digits) < 3:
            raise ValueError("radix window requires at least three digits")
        radix, multiplier, carries = self.radix, self.multiplier, self.carries
        if any(digit >= radix for digit in digits):
            raise ValueError("radix window contains an invalid digit")
        # Every all-zero triple emits zero. Retain the two boundary zeros so
        # the first nonzero and its ordered predecessor are still evaluated.
        zero_prefix = 0
        if len(digits) >= 32 and digits[0] == 0:
            leading = len(digits) - len(digits.lstrip(b"\0"))
            if leading > 2:
                zero_prefix = leading - 2
                digits = digits[zero_prefix:]
        result = bytearray(
            (
                multiplier * (multiplier * middle % radix + carries[left])
                + multiplier * (multiplier * right % radix + carries[middle]) // radix
            )
            % radix
            for left, middle, right in zip(digits, digits[1:], digits[2:], strict=False)
        )
        return bytearray(zero_prefix) + result if zero_prefix else result

    def open_window_steps(
        self, digits: bytes | bytearray, pairs: int, *, max_work: int
    ) -> bytearray:
        """Apply a precharged finite row action, retaining a compact zero prefix.

        ``max_work`` bounds the original full-row output-cell count. It does
        not grant source or exterior authority. Source validation is performed
        before compression, and the returned row has its complete extent.
        """
        from number_compiler.arithmetic.contracts.block_effect import (
            BlockContextBudgetExceeded,
        )

        if type(digits) not in (bytes, bytearray):
            raise TypeError("radix window must be bytes or bytearray")
        if type(pairs) is not int or pairs < 0:
            raise ValueError("radix window pair count must be nonnegative")
        if type(max_work) is not int or max_work < 0:
            raise ValueError("radix window work bound must be nonnegative")
        width = len(digits)
        if not width or pairs > (width - 1) // 2:
            raise ValueError("radix window requires a complete causal halo")
        if pairs * (width - pairs - 1) > max_work:
            raise BlockContextBudgetExceeded("radix window exceeds its work bound")
        if pairs == 0:
            if any(digit >= self.radix for digit in digits):
                raise ValueError("radix window contains an invalid digit")
            return bytearray(digits)
        if pairs == 1:
            return self.open_window(digits)
        if width < 32 or digits[:3] != bytes(3):
            row = self.open_window(digits)
            for _ in range(1, pairs):
                row = self.open_window(row)
            return row
        if any(digit >= self.radix for digit in digits):
            raise ValueError("radix window contains an invalid digit")
        tail = bytearray(digits.lstrip(b"\0"))
        prefix = width - len(tail)
        for _ in range(pairs):
            if not tail:
                # The complete live aperture is zero. Every subsequent open
                # row is zero, and its final extent was preflighted above.
                return bytearray(width - 2 * pairs)
            if prefix >= 2:
                prefix -= 2
                tail = self.open_window(bytearray(2) + tail)
            else:
                tail = self.open_window(bytearray(prefix) + tail)
                prefix = 0
            shortened = tail.lstrip(b"\0")
            prefix += len(tail) - len(shortened)
            tail = shortened
        return bytearray(prefix) + tail
