"""Bounded theorem admission for symbolic Fermat/Mersenne candidates."""

from __future__ import annotations

from dataclasses import dataclass, field
from weakref import ReferenceType, ref

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.symbolic_extent import DyadicExtent


def require_special_candidate_budget(
    family: str,
    parameter: int,
    max_candidate_bits: int = 1_000_000,
) -> int | DyadicExtent:
    """Return the symbolic candidate width after checking an explicit bit cap."""
    if type(family) is not str or family not in ("fermat", "mersenne"):
        raise ValueError(family)
    if type(parameter) is not int or parameter < 0:
        raise ValueError("special parameter must be a nonnegative exact integer")
    if family == "mersenne" and parameter < 2:
        raise ValueError(parameter)
    if type(max_candidate_bits) is not int or max_candidate_bits < 1:
        raise ValueError("max_candidate_bits must be a positive exact integer")
    bits: int | DyadicExtent = (
        DyadicExtent(parameter, 1) if family == "fermat" else parameter
    )
    if bits > max_candidate_bits:
        raise ValueError("candidate exceeds max_candidate_bits")
    return bits


@dataclass(frozen=True, slots=True, weakref_slot=True)
class _PrimeExponent:
    exponent: int
    _issuer: object = field(default=None, init=False, repr=False, compare=False)


_ISSUER = object()


def _admit_prime_exponent(exponent: int) -> _PrimeExponent | None:
    """Check this exact u64 source and issue a mutation-detecting capability."""
    p = require_integer(exponent, "Mersenne exponent", 2, (1 << 64) - 1)
    from number_compiler.sequences.power_numbers.numbers import (
        mersenne_exponent_is_prime,
    )

    if not mersenne_exponent_is_prime(p):
        return None
    result = _PrimeExponent(p)
    object.__setattr__(result, "_issuer", (_ISSUER, ref(result), p))
    return result


def _validate_prime_exponent(admission: object, exponent: int) -> None:
    if type(admission) is not _PrimeExponent or type(exponent) is not int:
        raise ValueError("Mersenne prime exponent admission is foreign or stale")
    seal = admission._issuer
    if (
        type(admission.exponent) is not int
        or admission.exponent != exponent
        or type(seal) is not tuple
        or len(seal) != 3
        or seal[0] is not _ISSUER
        or type(seal[1]) is not ReferenceType
        or seal[1]() is not admission
        or type(seal[2]) is not int
        or seal[2] != exponent
    ):
        raise ValueError("Mersenne prime exponent admission is foreign or stale")


__all__ = ["require_special_candidate_budget"]
