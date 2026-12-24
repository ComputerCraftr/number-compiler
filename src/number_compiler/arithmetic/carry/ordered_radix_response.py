"""Ordered local radix response; callers own source and exterior admission."""

from dataclasses import dataclass, field

from number_compiler.arithmetic.contracts.input_validation import require_integer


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
        return bytearray(
            (
                multiplier * (multiplier * middle % radix + carries[left])
                + multiplier * (multiplier * right % radix + carries[middle]) // radix
            )
            % radix
            for left, middle, right in zip(digits, digits[1:], digits[2:], strict=False)
        )
