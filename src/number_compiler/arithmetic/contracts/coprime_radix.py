"""Typed bounded geometry for finite coprime reversal sources."""

from dataclasses import dataclass
from math import gcd

from number_compiler.arithmetic.contracts.input_validation import require_integer


@dataclass(frozen=True, slots=True)
class CoprimeRadix:
    """Admit the bounded radix/multiplier pair before source acquisition."""

    radix: int
    multiplier: int

    def __post_init__(self) -> None:
        radix = require_integer(self.radix, "radix", 3, 16)
        multiplier = require_integer(self.multiplier, "multiplier", 2)
        if multiplier >= radix or gcd(radix, multiplier) != 1:
            raise ValueError("require 2 <= multiplier < radix and coprime")
