"""Bounded polynomial source actions that issue checked proper divisors.

All coefficients and pivots are reduced in the actual candidate ring. A
source polynomial is a finite integer word, and its conjugate roots do not
represent a selected physical XOR phase. A missing gcd is inconclusive.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from math import gcd
from weakref import ReferenceType, ref

from number_compiler.sequences.power_numbers.admission import (
    require_special_candidate_budget,
)

# Bounded integer words, in ascending degree. They are arithmetic source
# actions, independent of the candidate and any factors found from it.
_FERMAT_CUBICS = ((2, 1, 1, 1), (2, -1, -1, 1), (1, 1, 1, 2), (1, -1, -1, 2))
_MERSENNE_WORDS = (
    (-2, -2, 1),
    (-2, 0, -2, 1),
    (1, -1, 2, 2),
    (1, -2, -2, -1, 2),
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
    version: int = 1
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
            or self.version != 1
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
            or any(type(value) is not int or abs(value) > 4096 for value in self.source)
            or not self.source[-1]
            or any(
                type(value) is not int or value < 0
                for value in (self.products, self.pivots, self.norm_levels)
            )
        ):
            raise ValueError("invalid factored quotient evidence")
        if self.family == "fermat":
            if self.parameter > 13 or self.source not in _FERMAT_CUBICS:
                raise ValueError("foreign Fermat quotient source")
            prefix = "signed-cubic-dyadic-k"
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
            ):
                raise ValueError("foreign Mersenne source phase")
            expected = (1 << self.parameter) - 1
        if self.factor * self.cofactor != expected:
            raise ValueError("quotient factor does not bind its source candidate")


class _Exhausted(Exception):
    pass


@dataclass(slots=True)
class _Work:
    limit: int
    products: int = 0
    pivots: int = 0
    norm_levels: int = 0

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
        "version": 1,
    }
    for name, value in fields.items():
        object.__setattr__(result, name, value)
    object.__setattr__(result, "_seal", (_ISSUER, ref(result), result._snapshot()))
    result.validate()
    return result


def _validate_budget(max_products: int) -> None:
    if type(max_products) is not int or max_products < 0:
        raise ValueError("max_products must be a nonnegative integer")


def fermat_factored_quotient(
    index: int, *, max_candidate_bits: int = 1_000_000, max_products: int = 4096
) -> FactoredQuotient | None:
    """Contract two signed cubic sources through every proper dyadic depth."""
    require_special_candidate_budget("fermat", index, max_candidate_bits)
    _validate_budget(max_products)
    if index < 2 or index > 13 or not max_products:
        return None
    modulus = (1 << (1 << index)) + 1
    work = _Work(max_products)
    try:
        for k in range(index):
            for source in _FERMAT_CUBICS:
                polynomial = list(source)
                for _ in range(index - k):
                    even = _multiply(polynomial[::2], polynomial[::2], modulus, work)
                    odd = _multiply(polynomial[1::2], polynomial[1::2], modulus, work)
                    polynomial = [
                        (
                            (even[i] if i < len(even) else 0)
                            - (odd[i - 1] if 0 < i <= len(odd) else 0)
                        )
                        % modulus
                        for i in range(max(len(even), len(odd) + 1))
                    ]
                    work.norm_levels += 1
                value = (
                    sum(
                        coefficient * (-1 if i & 1 else 1)
                        for i, coefficient in enumerate(polynomial)
                    )
                    % modulus
                )
                factor = _proper_factor(modulus, value)
                if factor is not None:
                    return _issue(
                        "fermat",
                        index,
                        source,
                        f"signed-cubic-dyadic-k{k}",
                        factor,
                        modulus,
                        work,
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
            work.product()
            dividend[i] = value * pivot % modulus
        for i, value in enumerate(divisor):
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
            work.product()
            raw[top - dimension + i] = (
                raw[top - dimension + i] - coefficient * source[i]
            ) % modulus
    return raw[:dimension]


def _geometric_polynomial(
    exponent: int, source: list[int], inverse: int, modulus: int, work: _Work
) -> list[int]:
    dimension = len(source) - 1
    one = [1] + [0] * (dimension - 1)
    if dimension == 1:
        work.product()
        x = [(-source[0] * inverse) % modulus]
    else:
        x = [0, inverse] + [0] * (dimension - 2)
    result, total = one, [0] * dimension
    power, partial = x, one
    remaining = exponent
    while remaining:
        if remaining & 1:
            term = _quotient_product(result, partial, source, modulus, work)
            total = [(a + b) % modulus for a, b in zip(total, term, strict=True)]
            result = _quotient_product(result, power, source, modulus, work)
        remaining >>= 1
        if remaining:
            shifted = _quotient_product(power, partial, source, modulus, work)
            partial = [(a + b) % modulus for a, b in zip(partial, shifted, strict=True)]
            power = _quotient_product(power, power, source, modulus, work)
    return _trim(total)


def _mersenne_source(
    exponent: int, source: tuple[int, ...], modulus: int, work: _Work
) -> FactoredQuotient | None:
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
        )
    factor = _proper_factor(modulus, sum(source))
    if factor is not None:
        return _issue(
            "mersenne", exponent, source, "source-at-one", factor, modulus, work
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


def mersenne_factored_quotient(
    exponent: int, *, max_candidate_bits: int = 1_000_000, max_products: int = 4096
) -> FactoredQuotient | None:
    """Try the fixed bounded source grammar without assuming a prime verdict."""
    require_special_candidate_budget("mersenne", exponent, max_candidate_bits)
    _validate_budget(max_products)
    if not max_products or exponent > 16384:
        return None
    modulus = (1 << exponent) - 1
    work = _Work(max_products)
    try:
        for source in _MERSENNE_WORDS:
            result = _mersenne_source(exponent, source, modulus, work)
            if result is not None:
                return result
    except _Exhausted:
        return None
    return None
