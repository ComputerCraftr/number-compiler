"""Bounded divisor progression evidence for an admitted Mersenne source."""

from __future__ import annotations

from dataclasses import dataclass
from math import isqrt
from typing import Final

from number_compiler.sequences.power_numbers.admission import (
    PrimeExponentAdmission,
    validate_prime_exponent,
)


@dataclass(frozen=True, slots=True)
class MersenneProgressionCertificate:
    """Exact candidate, complete divisor slots and their checked remainders."""

    exponent: int
    candidate: int
    stride: int
    square_root: int
    residues: tuple[tuple[int, int], ...]


M13_PROGRESSION: Final = MersenneProgressionCertificate(
    13, 8191, 26, 90, ((27, 10), (53, 29), (79, 54))
)


def verify_mersenne_progression(
    admission: PrimeExponentAdmission,
    exponent: int,
    certificate: MersenneProgressionCertificate,
) -> bool:
    """Check the bounded source and all divisors permitted by the order law.

    The kernel-checked factor progression applies to every prime factor.  A
    composite has a prime factor at most its square root.  These checks cover
    every progression member below that bound, including composite members.
    """
    validate_prime_exponent(admission, exponent)
    if type(certificate) is not MersenneProgressionCertificate:
        return False
    if (
        exponent != 13
        or type(certificate.exponent) is not int
        or certificate.exponent != exponent
        or type(certificate.candidate) is not int
        or certificate.candidate != (1 << exponent) - 1
        or type(certificate.stride) is not int
        or certificate.stride != 2 * exponent
        or type(certificate.square_root) is not int
        or certificate.square_root != isqrt(certificate.candidate)
        or type(certificate.residues) is not tuple
    ):
        return False
    expected = tuple(
        range(certificate.stride + 1, certificate.square_root + 1, certificate.stride)
    )
    if len(certificate.residues) != len(expected):
        return False
    for slot, divisor in zip(certificate.residues, expected, strict=True):
        if type(slot) is not tuple or len(slot) != 2:
            return False
        value, remainder = slot
        if (
            type(value) is not int
            or value != divisor
            or type(remainder) is not int
            or not 0 < remainder < divisor
            or certificate.candidate % divisor != remainder
        ):
            return False
    return True
