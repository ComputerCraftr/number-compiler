"""Source-issued binary predecessors of bounded trinomial words.

The physical source is the finite GF(2) polynomial
``(1 + X**(shift*N) + X**(degree*N)) / P(X)`` with ``N = 2**k``.
The rational integer numerator is an independently useful quotient source;
its conjugate roots do not select a physical binary phase.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field
from functools import lru_cache
from weakref import ReferenceType, ref

_GRAMMAR = {(3, 2): 7, (3, 1): 7, (5, 1): 21, (5, 4): 21}
_ISSUER = object()


@lru_cache(maxsize=4)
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


@dataclass(frozen=True, slots=True)
class PredecessorTerm:
    """One signed, optionally reflected predecessor in an ordered source."""

    source: PredecessorSource
    sign: int
    reflected: bool

    def validate(self) -> None:
        if type(self.source) is not PredecessorSource:
            raise ValueError("quotient term has another predecessor owner")
        self.source.validate()
        if type(self.sign) is not int or self.sign not in (-1, 1):
            raise ValueError("quotient term has an invalid sign")
        if type(self.reflected) is not bool:
            raise ValueError("quotient term has an invalid reflection")


@dataclass(frozen=True, slots=True, init=False, weakref_slot=True)
class PredecessorRecipe:
    """An exact common-denominator combination of issued source actions."""

    terms: tuple[PredecessorTerm, ...]
    numerator: tuple[int, ...]
    denominator: int
    _seal: tuple[object, ...] = field(init=False, repr=False, compare=False)

    def __init__(self) -> None:
        raise TypeError("predecessor recipe requires the checked issuer")

    def _snapshot(self) -> tuple[object, ...]:
        return (
            tuple(
                (id(term.source), term.source._snapshot(), term.sign, term.reflected)
                for term in self.terms
            ),
            self.numerator,
            self.denominator,
        )

    @property
    def predecessor_sources(self) -> tuple[PredecessorSource, ...]:
        self.validate()
        return tuple(term.source for term in self.terms)

    def validate(self) -> None:
        seal = getattr(self, "_seal", None)
        if (
            type(seal) is not tuple
            or len(seal) != 3
            or seal[0] is not _ISSUER
            or type(seal[1]) is not ReferenceType
            or seal[1]() is not self
        ):
            raise ValueError("predecessor recipe is foreign or changed")
        try:
            if seal[2] != self._snapshot():
                raise ValueError("predecessor recipe is foreign or changed")
        except (AttributeError, TypeError) as error:
            raise ValueError("predecessor recipe is foreign or changed") from error
        if type(self.terms) is not tuple or not 1 <= len(self.terms) <= 2:
            raise ValueError("quotient recipe must contain one or two sources")
        if any(type(term) is not PredecessorTerm for term in self.terms):
            raise ValueError("quotient recipe contains a foreign term")
        for term in self.terms:
            term.validate()
        if len({term.source.k for term in self.terms}) != 1:
            raise ValueError("quotient recipe has inconsistent source phases")
        numerator, denominator = _combine(self.terms)
        if self.numerator != numerator or self.denominator != denominator:
            raise ValueError("quotient recipe changed its numerator or denominator")


def _combine(terms: tuple[PredecessorTerm, ...]) -> tuple[tuple[int, ...], int]:
    denominator = min(term.source.denominator for term in terms)
    size = max(len(term.source.numerator) for term in terms)
    values = [0] * size
    for term in terms:
        scale, remainder = divmod(denominator, term.source.denominator)
        if remainder:
            raise ValueError("predecessor denominators have no admitted common source")
        coefficients = term.source.numerator
        if term.reflected:
            coefficients = coefficients[::-1]
        for index, coefficient in enumerate(coefficients):
            values[index] += term.sign * scale * coefficient
    while values and values[-1] == 0:
        values.pop()
    return tuple(values), denominator


def predecessor_recipe(terms: tuple[PredecessorTerm, ...]) -> PredecessorRecipe:
    """Build one checked combination and preserve its physical source handles."""
    if type(terms) is not tuple or not 1 <= len(terms) <= 2:
        raise ValueError("quotient recipe must contain one or two sources")
    if any(type(term) is not PredecessorTerm for term in terms):
        raise ValueError("quotient recipe contains a foreign term")
    for term in terms:
        term.validate()
    numerator, denominator = _combine(terms)
    result = object.__new__(PredecessorRecipe)
    object.__setattr__(result, "terms", terms)
    object.__setattr__(result, "numerator", numerator)
    object.__setattr__(result, "denominator", denominator)
    object.__setattr__(result, "_seal", (_ISSUER, ref(result), result._snapshot()))
    result.validate()
    return result


def predecessor_recipes(k: int) -> Iterator[PredecessorRecipe]:
    """Enumerate distinct source actions at one common physical scale."""
    from itertools import combinations

    sources = tuple(
        predecessor_source(degree, shift, k=k)
        for degree, shift in ((3, 2), (3, 1), (5, 1), (5, 4))
    )
    originals = tuple(PredecessorTerm(source, 1, False) for source in sources)
    reflections = tuple(PredecessorTerm(source, 1, True) for source in sources)
    seen: set[tuple[tuple[int, ...], int]] = set()
    pairs = tuple(combinations(originals, 2))
    pairs += tuple((left, right) for left in originals for right in reflections)
    pairs += tuple(combinations(reflections, 2))
    for term in originals:
        recipe = predecessor_recipe((term,))
        key = (recipe.numerator, recipe.denominator)
        if key not in seen:
            seen.add(key)
            yield recipe
    for left, right in pairs:
        for sign in (1, -1):
            after = PredecessorTerm(right.source, sign, right.reflected)
            recipe = predecessor_recipe((left, after))
            if len(recipe.numerator) < 2:
                continue
            key = (recipe.numerator, recipe.denominator)
            if key not in seen:
                seen.add(key)
                yield recipe
    for term in reflections:
        recipe = predecessor_recipe((term,))
        key = (recipe.numerator, recipe.denominator)
        if key not in seen:
            seen.add(key)
            yield recipe
