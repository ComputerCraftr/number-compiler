"""Bounded theorem admission for symbolic Fermat/Mersenne candidates."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Protocol, TypeVar, cast
from weakref import ReferenceType, ref

from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_object_tuple,
    require_integer,
)
from number_compiler.arithmetic.fields.symbolic_extent import DyadicExtent


class _SourceReceipt(Protocol):
    def source_snapshot(self) -> tuple[object, ...]: ...

    def validate(self) -> None: ...


_Receipt = TypeVar("_Receipt", bound=_SourceReceipt)


def issue_source_receipt(
    receipt_type: type[_Receipt], issuer: object, fields: Mapping[str, object]
) -> _Receipt:
    """Bind a source snapshot to the exact receipt and validate before returning it."""
    receipt = object.__new__(receipt_type)
    for name, value in fields.items():
        object.__setattr__(receipt, name, value)
    object.__setattr__(
        receipt, "_seal", (issuer, ref(receipt), receipt.source_snapshot())
    )
    receipt.validate()
    return receipt


def source_receipt_matches(
    receipt: _SourceReceipt, issuer: object, seal: object
) -> bool:
    """Check issuer and exact object identity before inspecting the payload."""
    if not is_exact_object_tuple(seal) or len(seal) != 3 or seal[0] is not issuer:
        return False
    owner = seal[1]
    if type(owner) is not ReferenceType:
        return False
    try:
        return (
            cast(ReferenceType[object], owner)() is receipt
            and seal[2] == receipt.source_snapshot()
        )
    except (AttributeError, TypeError):
        return False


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
class PrimeExponentAdmission:
    exponent: int
    _issuer: object = field(default=None, init=False, repr=False, compare=False)

    def validate(self, exponent: int) -> None:
        seal = self._issuer
        if (
            type(self.exponent) is not int
            or self.exponent != exponent
            or not is_exact_object_tuple(seal)
            or len(seal) != 3
            or seal[0] is not _ISSUER
            or type(seal[1]) is not ReferenceType
            or cast(ReferenceType[object], seal[1])() is not self
            or type(seal[2]) is not int
            or seal[2] != exponent
        ):
            raise ValueError("Mersenne prime exponent admission is foreign or stale")


_ISSUER = object()


def admit_prime_exponent(exponent: int) -> PrimeExponentAdmission | None:
    """Check this exact u64 source and issue a mutation-detecting capability."""
    p = require_integer(exponent, "Mersenne exponent", 2, (1 << 64) - 1)
    from number_compiler.sequences.power_numbers.numbers import (
        mersenne_exponent_is_prime,
    )

    if not mersenne_exponent_is_prime(p):
        return None
    result = PrimeExponentAdmission(p)
    object.__setattr__(result, "_issuer", (_ISSUER, ref(result), p))
    return result


def validate_prime_exponent(admission: object, exponent: int) -> None:
    if type(admission) is not PrimeExponentAdmission or type(exponent) is not int:
        raise ValueError("Mersenne prime exponent admission is foreign or stale")
    admission.validate(exponent)


__all__ = ["require_special_candidate_budget"]
