"""Source phases of a settled, padded decimal power-of-five band."""

from __future__ import annotations

from dataclasses import dataclass, field

from number_compiler.arithmetic.contracts.input_validation import require_integer


@dataclass(frozen=True, slots=True)
class SettledPow5Inlet:
    """A finite dyadic phase derived from the physical exponent."""

    exponent: int
    cut: int
    unit: int = field(init=False)

    def __post_init__(self) -> None:
        require_integer(self.cut, "settled cut", 4, 18)
        require_integer(self.exponent, "settled exponent", self.cut)
        modulus = 1 << self.cut
        phase = (self.exponent - self.cut) % self.period
        object.__setattr__(self, "unit", pow(5, phase, modulus))

    @property
    def period(self) -> int:
        return 1 << (self.cut - 2)

    def decimal_cut(self, depth: int, advance: int = 0) -> int:
        """Read a lower physical cut of this same source and its advance."""
        require_integer(depth, "inlet depth", 1, self.cut)
        require_integer(advance, "inlet advance", 0)
        modulus = 1 << depth
        phase = (self.cut - depth + advance) % (1 << max(0, depth - 2))
        return int(5**depth) * (self.unit * pow(5, phase, modulus) % modulus)

    def half_return_residue(self) -> int:
        """Issue the first half-sheet inlet after checking its actual partner."""
        partner = self.decimal_cut(self.cut, self.period // 2)
        high = 1 << (self.cut - 1)
        alternate = self.unit ^ high
        scale = int(5**self.cut)
        if partner != scale * alternate:
            raise ArithmeticError("settled inlet did not issue the opposite half sheet")
        return scale * self.unit
