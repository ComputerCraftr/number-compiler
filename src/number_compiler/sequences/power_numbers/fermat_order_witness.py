"""Bounded, preissued annihilator evidence for a Fermat primality demand."""

from __future__ import annotations

from dataclasses import dataclass
from math import gcd
from typing import Final


@dataclass(frozen=True, slots=True)
class FermatAnnihilatorEvidence:
    """A source-bound modular annihilator, not an asserted exact order."""

    index: int
    base: int
    exponent: int


# This exponent is supplied evidence.  Verifying it requires no order search.
F6_BASE_THREE_ANNIHILATOR: Final = FermatAnnihilatorEvidence(
    6, 3, 10_293_904_460_540_160
)


def _pow_mod(base: int, exponent: int, modulus: int) -> tuple[int, int]:
    value = 1
    squares = 0
    while exponent:
        if exponent & 1:
            value = value * base % modulus
        exponent >>= 1
        if exponent:
            base = base * base % modulus
            squares += 1
    return value, squares


def check_fermat_annihilator(
    evidence: FermatAnnihilatorEvidence,
) -> tuple[bool, int]:
    """Check the finite contradiction to Fermat's little theorem for F6.

    If F6 were prime, the base would have order dividing F6-1 as well as
    the supplied annihilator.  Consequently it would also be annihilated by
    their gcd.  The final modular check rejects that consequence.
    """
    if (
        type(evidence) is not FermatAnnihilatorEvidence
        or type(evidence.index) is not int
        or evidence.index != 6
        or type(evidence.base) is not int
        or evidence.base != 3
        or type(evidence.exponent) is not int
        or not 1 <= evidence.exponent < 1 << 64
    ):
        return False, 0
    modulus = (1 << 64) + 1
    common = gcd(evidence.exponent, modulus - 1)
    if gcd(evidence.base, modulus) != 1:
        return False, 0
    annihilated, squares = _pow_mod(evidence.base, evidence.exponent, modulus)
    if annihilated != 1:
        return False, squares
    projected, extra = _pow_mod(evidence.base, common, modulus)
    return projected != 1, squares + extra


def verifies_fermat_composite(evidence: FermatAnnihilatorEvidence) -> bool:
    """Return whether the supplied bounded evidence proves composite."""
    return check_fermat_annihilator(evidence)[0]
