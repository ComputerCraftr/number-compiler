"""Ordered dyadic cut transport with a known low defect."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.input_validation import require_integer


@dataclass(frozen=True, slots=True)
class DyadicCut:
    shift: int
    defect: int

    def __post_init__(self) -> None:
        require_integer(self.shift, "dyadic cut displacement", 0, 4096)
        require_integer(self.defect, "dyadic cut defect", 0)
        if self.defect.bit_length() > self.shift:
            raise ValueError("dyadic cut defect exceeds the low field")

    @classmethod
    def split(cls, source: int, shift: int) -> tuple[DyadicCut, int]:
        require_integer(source, "dyadic cut source", 0)
        require_integer(shift, "dyadic cut displacement", 0, 4096)
        receiving, defect = divmod(source, 1 << shift)
        return cls(shift, defect), receiving

    def recover(self, receiving: int) -> int:
        require_integer(receiving, "receiving dyadic field", 0)
        return (receiving << self.shift) + self.defect

    def then(self, following: DyadicCut) -> DyadicCut:
        if type(following) is not DyadicCut:
            raise TypeError("ordered transport requires a dyadic cut")
        return DyadicCut(
            self.shift + following.shift,
            self.defect + (following.defect << self.shift),
        )

    def apply(self, source: int) -> int:
        require_integer(source, "dyadic cut source", 0)
        receiving = source >> self.shift
        if self.recover(receiving) != source:
            raise ValueError("source does not admit the moving-cut defect")
        return receiving
