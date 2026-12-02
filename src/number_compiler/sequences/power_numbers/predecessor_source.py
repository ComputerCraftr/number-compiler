"""Source-issued binary predecessors of bounded trinomial words.

The physical source is the finite GF(2) polynomial
``(1 + X**(shift*N) + X**(degree*N)) / P(X)`` with ``N = 2**k``.
The rational integer numerator is an independently useful quotient source;
its conjugate roots do not select a physical binary phase.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from weakref import ReferenceType, ref

_GRAMMAR = {(3, 2): 7, (3, 1): 7, (5, 1): 21, (5, 4): 21}
_ISSUER = object()


def _inverse_period(degree: int, shift: int, period_length: int) -> tuple[int, ...]:
    """Invert the trinomial by formal-series recurrence and certify its period."""
    bits: list[int] = []
    for index in range(2 * period_length + degree):
        bits.append(
            int(index == 0)
            ^ (bits[index - shift] if index >= shift else 0)
            ^ (bits[index - degree] if index >= degree else 0)
        )
    period = tuple(bits[:period_length])
    if any(
        bits[index] != period[index % period_length]
        for index in range(period_length, len(bits))
    ):
        raise ArithmeticError("trinomial inverse does not close at its source period")
    return period


@dataclass(frozen=True, slots=True, init=False, weakref_slot=True)
class PredecessorSource:
    """One canonical physical predecessor and its exact rational numerator."""

    degree: int
    shift: int
    period_length: int
    period: tuple[int, ...]
    k: int
    phase: int
    length: int
    numerator: tuple[int, ...]
    denominator: int
    _seal: tuple[object, ...] = field(init=False, repr=False, compare=False)

    def __init__(self) -> None:
        raise TypeError("predecessor source requires the checked issuer")

    def _snapshot(self) -> tuple[object, ...]:
        return (
            self.degree,
            self.shift,
            self.period_length,
            self.period,
            self.k,
            self.phase,
            self.length,
            self.numerator,
            self.denominator,
        )

    def validate(self) -> None:
        seal = getattr(self, "_seal", None)
        if (
            type(seal) is not tuple
            or len(seal) != 3
            or seal[0] is not _ISSUER
            or type(seal[1]) is not ReferenceType
            or seal[1]() is not self
            or seal[2] != self._snapshot()
        ):
            raise ValueError("predecessor source is foreign or changed")
        if (
            _GRAMMAR.get((self.degree, self.shift)) != self.period_length
            or type(self.k) is not int
            or not 0 <= self.k <= 4096
            or self.phase != self.k % 6
            or self.length != self.degree * ((1 << self.k) - 1) + 1
            or self.denominator != 1 - (1 << self.period_length)
        ):
            raise ValueError("predecessor source lost its exact grammar")


def predecessor_source(degree: int, shift: int, *, k: int) -> PredecessorSource:
    """Issue the exact GF(2) inverse word and its signed numerator action."""
    if type(degree) is not int or type(shift) is not int:
        raise TypeError("trinomial positions must be exact integers")
    period_length = _GRAMMAR.get((degree, shift))
    if period_length is None:
        raise ValueError("trinomial is outside the admitted source grammar")
    if type(k) is not int or not 0 <= k <= 4096:
        raise ValueError("predecessor scale exceeds its exact source bound")
    period = _inverse_period(degree, shift, period_length)
    phase_shift = shift * pow(2, k, period_length)
    value = sum(bit << index for index, bit in enumerate(period))
    middle = sum(
        bit * (1 - 2 * period[(index + phase_shift) % period_length]) * (1 << index)
        for index, bit in enumerate(period)
    )
    numerator = [0] * (degree + 1)
    numerator[0], numerator[shift], numerator[degree] = value, middle, -value
    result = object.__new__(PredecessorSource)
    values = {
        "degree": degree,
        "shift": shift,
        "period_length": period_length,
        "period": period,
        "k": k,
        "phase": k % 6,
        "length": degree * ((1 << k) - 1) + 1,
        "numerator": tuple(numerator),
        "denominator": 1 - (1 << period_length),
    }
    for name, attribute in values.items():
        object.__setattr__(result, name, attribute)
    object.__setattr__(result, "_seal", (_ISSUER, ref(result), result._snapshot()))
    result.validate()
    return result
