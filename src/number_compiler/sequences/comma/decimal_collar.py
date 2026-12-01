"""Bounded physical decimal reads from an admitted signed collar."""

from __future__ import annotations

from collections.abc import Generator
from dataclasses import dataclass

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import iter_digits_lsd

_DECIMAL_ASCII = bytes.maketrans(bytes(range(10)), b"0123456789")


@dataclass(frozen=True, slots=True)
class DecimalCollar:
    """The finite edges and homogeneous middle of a normalized decimal word.

    Digits and coordinates run from the units end. Source proof admission,
    owner lifecycle and resource reservations belong to the issuing caller.
    """

    low: tuple[int, ...]
    run_digit: int
    run_length: int
    high: tuple[int, ...]
    width: int

    @classmethod
    def create(
        cls,
        coefficient: int,
        exponent: int,
        correction: int,
        *,
        max_operand_bits: int,
    ) -> DecimalCollar | None:
        """Represent coefficient * 10**exponent + correction when guarded."""
        coefficient = require_integer(coefficient, "decimal coefficient", 0)
        exponent = require_integer(exponent, "decimal exponent", 0)
        if type(correction) is not int:
            raise TypeError("decimal correction must be an integer")
        max_operand_bits = require_integer(max_operand_bits, "operand bit budget", 1)
        if coefficient.bit_length() + abs(correction).bit_length() > max_operand_bits:
            return None
        if correction < 0:
            if coefficient == 0:
                return None
            low = tuple(9 - digit for digit in iter_digits_lsd(-correction - 1, 10))
            if len(low) > exponent:
                return None
            high_value = coefficient - 1
            high = tuple(iter_digits_lsd(high_value, 10)) if high_value else ()
            run_digit = 9
            run_length = exponent - len(low)
        else:
            low = tuple(iter_digits_lsd(correction, 10)) if correction else ()
            if len(low) > exponent:
                return None
            high = tuple(iter_digits_lsd(coefficient, 10)) if coefficient else ()
            run_digit = 0
            run_length = exponent - len(low)
        if high:
            width = exponent + len(high)
        elif run_digit and run_length:
            width = exponent
        else:
            width = len(low)
            while width and not low[width - 1]:
                width -= 1
            width = max(width, 1)
        return cls(low, run_digit, run_length, high, width)

    def digit(self, position: int) -> int:
        """Return one zero-extended physical decimal digit."""
        position = require_integer(position, "digit coordinate", 0)
        if position >= self.width:
            return 0
        low_width = len(self.low)
        if position < low_width:
            return self.low[position]
        position -= low_width
        if position < self.run_length:
            return self.run_digit
        position -= self.run_length
        return self.high[position] if position < len(self.high) else 0

    def band(self, start: int, count: int) -> tuple[int, ...]:
        """Return a zero-extended units-first band."""
        start = require_integer(start, "digit coordinate", 0)
        count = require_integer(count, "digit count", 0)
        stop = min(start + count, self.width)
        digits: list[int] = []
        low_end = len(self.low)
        if start < low_end:
            digits.extend(self.low[start : min(stop, low_end)])
        run_end = low_end + self.run_length
        run_begin = max(start, low_end)
        if run_begin < min(stop, run_end):
            digits.extend([self.run_digit] * (min(stop, run_end) - run_begin))
        high_begin = max(start, run_end)
        if high_begin < stop:
            digits.extend(self.high[high_begin - run_end : stop - run_end])
        digits.extend([0] * (count - len(digits)))
        return tuple(digits)

    def packed16(self, start: int) -> int:
        """Return 16 units-first four-bit decimal digits in one 64-bit word."""
        start = require_integer(start, "digit coordinate", 0)
        if start >= self.width:
            return 0
        if len(self.low) <= start and start + 16 <= min(
            len(self.low) + self.run_length, self.width
        ):
            return 0x9999999999999999 if self.run_digit else 0
        # Pack the admitted bytes using a bounded word-RAM shuffle. The
        # following masks compact the low nibble of each byte in place.
        packed = int.from_bytes(bytes(self.band(start, 16)), "little")
        packed = (packed | (packed >> 4)) & 0x00FF00FF00FF00FF00FF00FF00FF00FF
        packed = (packed | (packed >> 8)) & 0x0000FFFF0000FFFF0000FFFF0000FFFF
        packed = (packed | (packed >> 16)) & 0x00000000FFFFFFFF00000000FFFFFFFF
        return (packed | (packed >> 32)) & 0xFFFFFFFFFFFFFFFF

    def iter_digits(self) -> Generator[int, None, None]:
        """Stream exactly the physical width, units first."""
        remaining = self.width
        low_count = min(remaining, len(self.low))
        yield from self.low[:low_count]
        remaining -= low_count
        run_count = min(remaining, self.run_length)
        for _ in range(run_count):
            yield self.run_digit
        remaining -= run_count
        yield from self.high[:remaining]
        if remaining and not self.high:
            yield 0

    def decimal_bytes(self, *, max_digits: int) -> bytes:
        """Render the physical word in decimal after the output-width guard."""
        max_digits = require_integer(max_digits, "decimal output digit budget", 0)
        if self.width > max_digits:
            raise ValueError("decimal output exceeds its digit budget")
        low_count = min(self.width, len(self.low))
        run_count = min(self.width - low_count, self.run_length)
        high_count = self.width - low_count - run_count
        low = bytes(self.low[:low_count])[::-1].translate(_DECIMAL_ASCII)
        high = bytes(self.high[:high_count])[::-1].translate(_DECIMAL_ASCII)
        if self.width == 1 and not low and not high and not run_count:
            return b"0"
        return b"".join((high, bytes((48 + self.run_digit,)) * run_count, low))
