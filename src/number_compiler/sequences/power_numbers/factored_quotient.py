"""Bounded polynomial source actions that issue checked proper divisors.

All coefficients and pivots are reduced in the actual candidate ring. A
source polynomial is a finite integer word, and its conjugate roots do not
represent a selected physical XOR phase. A missing gcd is inconclusive.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from itertools import chain
from math import gcd
from weakref import ReferenceType, ref

from number_compiler.sequences.power_numbers.admission import (
    require_special_candidate_budget,
)
from number_compiler.sequences.power_numbers.predecessor_source import (
    PredecessorRecipe,
    PredecessorSource,
    PredecessorTerm,
    predecessor_recipe,
    predecessor_recipes,
    predecessor_source,
)

_ISSUER = object()


@dataclass(frozen=True, slots=True, init=False, weakref_slot=True)
class FactoredQuotient:
    """One candidate-bound proper factor and measured source-action work."""

    family: str
    parameter: int
    source: tuple[int, ...]
    source_kind: str
    factor: int
    cofactor: int
    products: int
    pivots: int
    norm_levels: int
    source_actions: int
    source_recipe: PredecessorRecipe | None
    version: int = 2

    @property
    def predecessor_sources(self) -> tuple[PredecessorSource, ...]:
        return (
            () if self.source_recipe is None else self.source_recipe.predecessor_sources
        )

    _seal: tuple[object, ...] = field(init=False, repr=False, compare=False)

    def __init__(self) -> None:
        raise TypeError("factored quotient evidence requires the checked issuer")

    def _snapshot(self) -> tuple[object, ...]:
        return (
            self.family,
            self.parameter,
            self.source,
            self.source_kind,
            self.factor,
            self.cofactor,
            self.products,
            self.pivots,
            self.norm_levels,
            self.source_actions,
            self.source_recipe,
            self.version,
        )

    def validate(self) -> None:
        """Check the candidate identity and exact factor before publication."""
        seal = getattr(self, "_seal", None)
        if (
            type(seal) is not tuple
            or len(seal) != 3
            or seal[0] is not _ISSUER
            or type(seal[1]) is not ReferenceType
            or seal[1]() is not self
            or seal[2] != self._snapshot()
        ):
            raise ValueError("factored quotient evidence has changed or is foreign")
        if (
            type(self.version) is not int
            or self.version != 2
            or self.family not in ("fermat", "mersenne")
            or type(self.source_kind) is not str
            or type(self.parameter) is not int
            or self.parameter < (0 if self.family == "fermat" else 2)
            or type(self.factor) is not int
            or type(self.cofactor) is not int
            or self.factor <= 1
            or self.cofactor <= 1
            or type(self.source) is not tuple
            or not 2 <= len(self.source) <= 6
            or any(
                type(value) is not int or abs(value) > (1 << 42)
                for value in self.source
            )
            or not self.source[-1]
            or any(
                type(value) is not int or value < 0
                for value in (
                    self.products,
                    self.pivots,
                    self.norm_levels,
                    self.source_actions,
                )
            )
        ):
            raise ValueError("invalid factored quotient evidence")
        if self.source_recipe is not None:
            if type(self.source_recipe) is not PredecessorRecipe:
                raise ValueError("foreign predecessor quotient recipe")
            self.source_recipe.validate()
            if self.source_recipe.numerator != self.source:
                raise ValueError("quotient source and recipe differ")
        if self.family == "fermat":
            if self.parameter > 13 or self.source_recipe is None:
                raise ValueError("foreign Fermat quotient source")
            prefix = "predecessor-dyadic-k"
            if not self.source_kind.startswith(prefix):
                raise ValueError("foreign Fermat source phase")
            suffix = self.source_kind[len(prefix) :]
            if (
                not suffix.isascii()
                or not suffix.isdecimal()
                or str(int(suffix)) != suffix
                or int(suffix) >= self.parameter
            ):
                raise ValueError("foreign Fermat source phase")
            expected = (1 << (1 << self.parameter)) + 1
        else:
            if self.parameter > 16384:
                raise ValueError("foreign Mersenne quotient source")
            if self.source_kind not in (
                "leading-coefficient",
                "source-at-one",
                "geometric-euclid-pivot",
                "source-denominator",
            ):
                raise ValueError("foreign Mersenne source phase")
            expected = (1 << self.parameter) - 1
        if self.factor * self.cofactor != expected:
            raise ValueError("quotient factor does not bind its source candidate")
        if self.source_recipe is not None:
            denominator_gcd = gcd(expected, self.source_recipe.denominator)
            if denominator_gcd != 1 and denominator_gcd != self.factor:
                raise ValueError("quotient denominator is not admitted by this source")


class _Exhausted(Exception):
    pass


@dataclass(slots=True)
class _Work:
    limit: int
    products: int = 0
    pivots: int = 0
    norm_levels: int = 0
    source_actions: int = 0

    def product(self) -> None:
        if self.products >= self.limit:
            raise _Exhausted
        self.products += 1


def _multiply(
    left: list[int], right: list[int], modulus: int, work: _Work
) -> list[int]:
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            if x and y:
                work.product()
                result[i + j] = (result[i + j] + x * y) % modulus
    return result


def _proper_factor(modulus: int, value: int) -> int | None:
    factor = gcd(modulus, value)
    return factor if 1 < factor < modulus else None


def _issue(
    family: str,
    parameter: int,
    source: tuple[int, ...],
    kind: str,
    factor: int,
    modulus: int,
    work: _Work,
    recipe: PredecessorRecipe | None = None,
) -> FactoredQuotient:
    cofactor, rem = divmod(modulus, factor)
    if rem or not 1 < factor < modulus or cofactor <= 1:
        raise ArithmeticError("quotient did not produce a proper candidate divisor")
    result = object.__new__(FactoredQuotient)
    fields = {
        "family": family,
        "parameter": parameter,
        "source": source,
        "source_kind": kind,
        "factor": factor,
        "cofactor": cofactor,
        "products": work.products,
        "pivots": work.pivots,
        "norm_levels": work.norm_levels,
        "source_actions": work.source_actions,
        "source_recipe": recipe,
        "version": 2,
    }
    for name, value in fields.items():
        object.__setattr__(result, name, value)
    object.__setattr__(result, "_seal", (_ISSUER, ref(result), result._snapshot()))
    result.validate()
    return result


def _validate_budget(max_products: int) -> None:
    if type(max_products) is not int or max_products < 0:
        raise ValueError("max_products must be a nonnegative integer")


def _norm_step(polynomial: list[int], modulus: int, work: _Work) -> list[int]:
    even = _multiply(polynomial[::2], polynomial[::2], modulus, work)
    odd = _multiply(polynomial[1::2], polynomial[1::2], modulus, work)
    work.norm_levels += 1
    return [
        ((even[i] if i < len(even) else 0) - (odd[i - 1] if 0 < i <= len(odd) else 0))
        % modulus
        for i in range(max(len(even), len(odd) + 1))
    ]


def _norm_factor(polynomial: list[int], modulus: int) -> int | None:
    value = sum(c * (-1 if i & 1 else 1) for i, c in enumerate(polynomial)) % modulus
    return _proper_factor(modulus, value)


def fermat_predecessor_quotient(
    index: int,
    recipe: PredecessorRecipe,
    *,
    max_candidate_bits: int = 1_000_000,
    max_products: int = 4096,
) -> FactoredQuotient | None:
    """Contract one issued predecessor through the requested Fermat source cut."""
    require_special_candidate_budget("fermat", index, max_candidate_bits)
    _validate_budget(max_products)
    if type(recipe) is not PredecessorRecipe:
        raise ValueError("Fermat quotient requires a predecessor recipe")
    recipe.validate()
    k = recipe.terms[0].source.k
    if index < 2 or index > 13 or k >= index or not max_products:
        return None
    modulus = (1 << (1 << index)) + 1
    work = _Work(max_products)
    work.source_actions += 1
    kind = f"predecessor-dyadic-k{k}"
    denominator_gcd = gcd(modulus, recipe.denominator)
    if denominator_gcd != 1:
        if 1 < denominator_gcd < modulus:
            return _issue(
                "fermat",
                index,
                recipe.numerator,
                kind,
                denominator_gcd,
                modulus,
                work,
                recipe,
            )
        return None
    polynomial = list(recipe.numerator)
    try:
        for _ in range(index - k):
            polynomial = _norm_step(polynomial, modulus, work)
    except _Exhausted:
        return None
    factor = _norm_factor(polynomial, modulus)
    return (
        None
        if factor is None
        else _issue(
            "fermat", index, recipe.numerator, kind, factor, modulus, work, recipe
        )
    )


def _rescale_recipe(recipe: PredecessorRecipe, k: int) -> PredecessorRecipe:
    return predecessor_recipe(
        tuple(
            PredecessorTerm(
                predecessor_source(term.source.degree, term.source.shift, k=k),
                term.sign,
                term.reflected,
            )
            for term in recipe.terms
        )
    )


def fermat_factored_quotient(
    index: int, *, max_candidate_bits: int = 1_000_000, max_products: int = 4096
) -> FactoredQuotient | None:
    """Contract generated predecessor actions through reusable norm ladders."""
    require_special_candidate_budget("fermat", index, max_candidate_bits)
    _validate_budget(max_products)
    if index < 2 or index > 13 or not max_products:
        return None
    modulus = (1 << (1 << index)) + 1
    work = _Work(max_products)
    try:
        for phase in range(min(6, index)):
            for recipe in predecessor_recipes(phase):
                work.source_actions += 1
                denominator_gcd = gcd(modulus, recipe.denominator)
                if denominator_gcd != 1:
                    if 1 < denominator_gcd < modulus:
                        return _issue(
                            "fermat",
                            index,
                            recipe.numerator,
                            f"predecessor-dyadic-k{phase}",
                            denominator_gcd,
                            modulus,
                            work,
                            recipe,
                        )
                    continue
                polynomial = list(recipe.numerator)
                for depth in range(1, index - phase + 1):
                    polynomial = _norm_step(polynomial, modulus, work)
                    k = index - depth
                    if k % 6 != phase:
                        continue
                    factor = _norm_factor(polynomial, modulus)
                    if factor is not None:
                        selected = recipe if k == phase else _rescale_recipe(recipe, k)
                        if selected.numerator != recipe.numerator:
                            raise ArithmeticError(
                                "periodic source changed across the norm ladder"
                            )
                        return _issue(
                            "fermat",
                            index,
                            selected.numerator,
                            f"predecessor-dyadic-k{k}",
                            factor,
                            modulus,
                            work,
                            selected,
                        )
    except _Exhausted:
        return None
    return None


def _trim(polynomial: list[int]) -> list[int]:
    while polynomial and not polynomial[-1]:
        polynomial.pop()
    return polynomial


def _divide_remainder(
    dividend: list[int], divisor: list[int], modulus: int, work: _Work
) -> list[int]:
    """Fraction-free remainder, after separately checking the pivot is a unit."""
    while len(dividend) >= len(divisor):
        pivot = divisor[-1]
        lead = dividend[-1]
        offset = len(dividend) - len(divisor)
        for i, value in enumerate(dividend):
            if value:
                work.product()
                dividend[i] = value * pivot % modulus
        for i, value in enumerate(divisor):
            if value:
                work.product()
                dividend[offset + i] = (dividend[offset + i] - lead * value) % modulus
        _trim(dividend)
    return dividend


def _quotient_product(
    left: list[int], right: list[int], source: list[int], modulus: int, work: _Work
) -> list[int]:
    raw = _multiply(left, right, modulus, work)
    dimension = len(source) - 1
    for top in range(len(raw) - 1, dimension - 1, -1):
        coefficient = raw[top]
        for i in range(dimension):
            if coefficient and source[i]:
                work.product()
                raw[top - dimension + i] = (
                    raw[top - dimension + i] - coefficient * source[i]
                ) % modulus
    return raw[:dimension]


def _linear_companion_shift(
    value: list[int], source: list[int], inverse: int, modulus: int, work: _Work
) -> list[int]:
    """Apply Y = Z/a_d in the monic integer companion without opening powers."""
    top = value[-1]
    result: list[int] = []
    for index in range(len(value)):
        coefficient = value[index - 1] if index else 0
        if top and source[index]:
            work.product()
            coefficient -= top * source[index]
        if coefficient and inverse != 1:
            work.product()
            coefficient *= inverse
        result.append(coefficient % modulus)
    return result


def _geometric_polynomial(
    exponent: int, source: list[int], inverse: int, modulus: int, work: _Work
) -> list[int]:
    """Power the true geometric sum with one product per doubled block."""
    if not exponent:
        return []
    total = [1] + [0] * (len(source) - 2)
    for bit in range(exponent.bit_length() - 2, -1, -1):
        shifted = _linear_companion_shift(total, source, inverse, modulus, work)
        factor = [(a - b) % modulus for a, b in zip(shifted, total, strict=True)]
        factor[0] = (factor[0] + 2) % modulus
        total = _quotient_product(total, factor, source, modulus, work)
        if (exponent >> bit) & 1:
            total = _linear_companion_shift(total, source, inverse, modulus, work)
            total[0] = (total[0] + 1) % modulus
    return _trim(total)


def _mersenne_source(
    exponent: int,
    source: tuple[int, ...],
    modulus: int,
    work: _Work,
    recipe: PredecessorRecipe | None = None,
) -> FactoredQuotient | None:
    work.source_actions += 1
    if recipe is not None:
        denominator_gcd = gcd(modulus, recipe.denominator)
        if denominator_gcd != 1:
            if 1 < denominator_gcd < modulus:
                return _issue(
                    "mersenne",
                    exponent,
                    source,
                    "source-denominator",
                    denominator_gcd,
                    modulus,
                    work,
                    recipe,
                )
            return None
    leading_factor = _proper_factor(modulus, source[-1])
    if leading_factor is not None:
        return _issue(
            "mersenne",
            exponent,
            source,
            "leading-coefficient",
            leading_factor,
            modulus,
            work,
            recipe,
        )
    factor = _proper_factor(modulus, sum(source))
    if factor is not None:
        return _issue(
            "mersenne", exponent, source, "source-at-one", factor, modulus, work, recipe
        )
    leading = source[-1] % modulus
    if not leading:
        return None
    inverse = pow(leading, -1, modulus)
    degree = len(source) - 1
    powers = [1]
    for _ in range(max(0, degree - 1)):
        work.product()
        powers.append(powers[-1] * leading % modulus)
    monic: list[int] = []
    for i, coefficient in enumerate(source[:-1]):
        work.product()
        monic.append(coefficient * powers[degree - 1 - i] % modulus)
    monic.append(1)
    geometric = _geometric_polynomial(exponent, monic, inverse, modulus, work)
    earlier = monic
    while geometric:
        work.pivots += 1
        factor = _proper_factor(modulus, geometric[-1])
        if factor is not None:
            return _issue(
                "mersenne",
                exponent,
                source,
                "geometric-euclid-pivot",
                factor,
                modulus,
                work,
                recipe,
            )
        earlier, geometric = (
            geometric,
            _divide_remainder(earlier, geometric[:], modulus, work),
        )
    return None


def mersenne_polynomial_quotient(
    exponent: int,
    source: tuple[int, ...],
    *,
    max_candidate_bits: int = 1_000_000,
    max_products: int = 4096,
) -> FactoredQuotient | None:
    """Issue from a bounded signed polynomial and the genuine geometric sum."""
    require_special_candidate_budget("mersenne", exponent, max_candidate_bits)
    _validate_budget(max_products)
    if (
        type(source) is not tuple
        or not 2 <= len(source) <= 6
        or any(type(c) is not int or abs(c) > 4096 for c in source)
        or not source[-1]
    ):
        raise ValueError(
            "source must be a signed integer word of degree one through five"
        )
    if not max_products or exponent > 16384:
        return None
    modulus = (1 << exponent) - 1
    try:
        return _mersenne_source(exponent, source, modulus, _Work(max_products))
    except _Exhausted:
        return None


def mersenne_predecessor_quotient(
    exponent: int,
    recipe: PredecessorRecipe,
    *,
    max_candidate_bits: int = 1_000_000,
    max_products: int = 4096,
) -> FactoredQuotient | None:
    """Apply one explicitly source-issued predecessor recipe to the candidate."""
    require_special_candidate_budget("mersenne", exponent, max_candidate_bits)
    _validate_budget(max_products)
    if type(recipe) is not PredecessorRecipe:
        raise ValueError("Mersenne quotient requires a predecessor recipe")
    recipe.validate()
    if not max_products or exponent > 16384:
        return None
    if len(recipe.numerator) < 2:
        return None
    try:
        return _mersenne_source(
            exponent, recipe.numerator, (1 << exponent) - 1, _Work(max_products), recipe
        )
    except _Exhausted:
        return None


def mersenne_factored_quotient(
    exponent: int, *, max_candidate_bits: int = 1_000_000, max_products: int = 4096
) -> FactoredQuotient | None:
    """Try generated GF(2) predecessor sources without assuming primality."""
    require_special_candidate_budget("mersenne", exponent, max_candidate_bits)
    _validate_budget(max_products)
    if not max_products or exponent > 256:
        return None
    modulus = (1 << exponent) - 1
    work = _Work(max_products)
    # Start with the maximal-period boundary tap in each source phase.
    # This ordering is independent of the candidate and only changes work order.
    initial = (
        predecessor_recipe((PredecessorTerm(predecessor_source(5, 4, k=k), 1, False),))
        for k in range(6)
    )
    remainder = (recipe for k in range(6) for recipe in predecessor_recipes(k))
    seen: set[tuple[tuple[int, ...], int]] = set()
    try:
        for recipe in chain(initial, remainder):
            key = (recipe.numerator, recipe.denominator)
            if key in seen:
                continue
            seen.add(key)
            result = _mersenne_source(exponent, recipe.numerator, modulus, work, recipe)
            if result is not None:
                return result
    except _Exhausted:
        return None
    return None
