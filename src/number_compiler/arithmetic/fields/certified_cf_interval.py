"""Finite continued-fraction readout from a supplied exact interval.

This arithmetic owner does not authenticate the interval's source.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol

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
    """A residual may be unbounded above and may also terminate exactly."""

    coefficients: tuple[int, ...]
    lower: Fraction | None
    upper: Fraction | None
    complete: bool
    may_terminate: bool = False


class CFBracketSource(Protocol):
    """A typed source that issues its own exact closed bracket."""

    def bracket(self, source_digits: int) -> tuple[Fraction, Fraction]: ...


def read_source_interval(
    source: CFBracketSource,
    source_digits: int,
    coefficients: int,
    *,
    budget: CFReadoutBudget,
) -> GuardedCFInterval:
    """Reserve both limits before requesting the source's finite bracket.

    Source authentication and the meaning of ``source_digits`` belong to the
    typed source; this owner checks the resulting interval and reciprocals.
    """
    require_integer(source_digits, "source_digits", 0)
    require_integer(coefficients, "coefficients", 0)
    if type(budget) is not CFReadoutBudget:
        raise TypeError("budget must be a CFReadoutBudget")
    if coefficients == 0:
        budget.reserve(0, 0)
        return GuardedCFInterval((), None, None, True)
    demand = budget.reserve(source_digits, coefficients)
    lower, upper = source.bracket(source_digits)
    return read_guarded_interval(lower, upper, demand)


def read_guarded_interval(
    lower: Fraction, upper: Fraction, demand: _CFReservation
) -> GuardedCFInterval:
    """Read up to count digits; stop before an unsafe reciprocal.

    A reservation is consumed once. A reciprocal requires the whole closed
    interval strictly inside a single integer cell. An exact integer ends
    the expansion without a reciprocal or a residual interval.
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
        if lower == upper == digit:
            coefficients.append(digit)
            return GuardedCFInterval(
                tuple(coefficients), None, None, len(coefficients) == count
            )
        if lower == digit and upper < digit + 1:
            # Every source in this closed cell has this floor. Its remaining
            # expansion may terminate at the lower endpoint; nonterminating
            # reciprocals have a finite lower bound but no finite upper bound.
            coefficients.append(digit)
            return GuardedCFInterval(
                tuple(coefficients),
                1 / (upper - digit),
                None,
                len(coefficients) == count,
                True,
            )
        if not (digit < lower and upper < digit + 1):
            return GuardedCFInterval(tuple(coefficients), lower, upper, False)
        coefficients.append(digit)
        lower, upper = 1 / (upper - digit), 1 / (lower - digit)
    return GuardedCFInterval(tuple(coefficients), lower, upper, True)
