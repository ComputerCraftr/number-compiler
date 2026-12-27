"""Finite continued-fraction readout from a supplied exact interval.

This arithmetic owner does not authenticate the interval's source.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from number_compiler.arithmetic.contracts.input_validation import require_integer


@dataclass(slots=True)
class _CFReservation:
    coefficients: int
    used: bool = False


@dataclass(slots=True)
class CFReadoutBudget:
    """Cumulative source-digit and coefficient reservations."""

    max_source_digits: int
    max_coefficients: int
    source_digits: int = 0
    coefficients: int = 0

    def __post_init__(self) -> None:
        require_integer(self.max_source_digits, "max_source_digits", 0)
        require_integer(self.max_coefficients, "max_coefficients", 0)
        require_integer(self.source_digits, "source_digits", 0, self.max_source_digits)
        require_integer(self.coefficients, "coefficients", 0, self.max_coefficients)

    def reserve(self, source_digits: int, coefficients: int) -> _CFReservation:
        require_integer(source_digits, "source_digits", 0)
        require_integer(coefficients, "coefficients", 0)
        if self.source_digits + source_digits > self.max_source_digits:
            raise ValueError("continued-fraction source digit budget exceeded")
        if self.coefficients + coefficients > self.max_coefficients:
            raise ValueError("continued-fraction coefficient budget exceeded")
        self.source_digits += source_digits
        self.coefficients += coefficients
        return _CFReservation(coefficients)


@dataclass(frozen=True, slots=True)
class GuardedCFInterval:
    coefficients: tuple[int, ...]
    lower: Fraction | None
    upper: Fraction | None
    complete: bool


def read_guarded_interval(
    lower: Fraction, upper: Fraction, demand: _CFReservation
) -> GuardedCFInterval:
    """Read up to count digits; stop before an unsafe reciprocal.

    A reservation is consumed once. Endpoints are closed and must fit
    strictly inside one integer cell at each step.
    """
    if type(demand) is not _CFReservation or demand.used:
        raise ValueError("an unused coefficient reservation is required")
    demand.used = True
    count = demand.coefficients
    if type(lower) is not Fraction or type(upper) is not Fraction:
        raise TypeError("interval endpoints must be exact fractions")
    if lower > upper:
        raise ValueError("interval endpoints must be ordered")
    coefficients: list[int] = []
    for _ in range(count):
        digit = lower.numerator // lower.denominator
        if not (digit < lower and upper < digit + 1):
            return GuardedCFInterval(tuple(coefficients), lower, upper, False)
        coefficients.append(digit)
        lower, upper = 1 / (upper - digit), 1 / (lower - digit)
    return GuardedCFInterval(tuple(coefficients), lower, upper, True)
