"""Bounded, preissued annihilator evidence for a Fermat primality demand."""

from __future__ import annotations

import json
from dataclasses import dataclass
from hashlib import sha256
from importlib.resources import files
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


@dataclass(frozen=True, slots=True)
class FermatSignedRotationEvidence:
    """One admitted source anchor in a Fermat negacyclic residue ring."""

    index: int
    base: int
    anchor_level: int
    phase: int


F4_BASE_THREE_SIGNED_ROTATION: Final = FermatSignedRotationEvidence(4, 3, 11, 19)


FERMAT_FOUR_ANCHOR_ASSET: Final = "kernels/fermat_four_source_anchor_v1.json"
FERMAT_FOUR_ANCHOR_SHA256: Final = (
    "7830eef92e6bcce9cbc9a1886c4febdcf8cb517c16f0e01b25894477534e3516"
)
FERMAT_FOUR_ANCHOR_SESSION: Final = "Etale_Primary_Carry"
FERMAT_FOUR_ANCHOR_THEOREM: Final = (
    "Fermat_Four_Signed_Rotation.fermat_four_source_anchor"
)


def decode_fermat_four_anchor(payload: bytes) -> FermatSignedRotationEvidence:
    """Admit exactly the registered, kernel-issued F4 source anchor export."""
    if (
        type(payload) is not bytes
        or len(payload) != 126
        or sha256(payload).hexdigest() != FERMAT_FOUR_ANCHOR_SHA256
    ):
        raise ValueError("Fermat source anchor is not the registered proof export")
    try:
        record = json.loads(payload)
    except (UnicodeDecodeError, ValueError) as error:
        raise ValueError("Fermat source anchor is malformed") from error
    expected = {
        "version": 1,
        "base": 3,
        "source_exponent": 2048,
        "modulus": 65537,
        "source_residue": 65529,
        "rotation_base": 2,
        "rotation_exponent": 19,
    }
    if (
        type(record) is not dict
        or record != expected
        or any(type(value) is not int for value in record.values())
    ):
        raise ValueError("Fermat source anchor has another source or phase")
    return FermatSignedRotationEvidence(4, 3, 11, 19)


def _read_fermat_four_anchor() -> bytes | None:
    try:
        asset = files("number_compiler").joinpath(FERMAT_FOUR_ANCHOR_ASSET)
        with asset.open("rb") as stream:
            return stream.read(127)
    except (FileNotFoundError, ModuleNotFoundError, OSError):
        return None


def check_fermat_signed_rotation(
    evidence: FermatSignedRotationEvidence,
) -> tuple[bool, int]:
    """Authenticate F4's source anchor, then transport its signed phase.

    A registered proof export supplies the checked anchor. If it is absent or
    altered, binary modular powering checks the source and reports every
    squaring. Remaining steps double a phase modulo twice the Fermat width.
    """
    if (
        type(evidence) is not FermatSignedRotationEvidence
        or type(evidence.index) is not int
        or evidence.index != 4
        or type(evidence.base) is not int
        or evidence.base != 3
        or type(evidence.anchor_level) is not int
        or evidence.anchor_level != 11
        or type(evidence.phase) is not int
    ):
        return False, 0
    width = 1 << evidence.index
    if not 0 <= evidence.phase < 2 * width:
        return False, 0
    modulus = (1 << width) + 1
    # The signed generator has exact order 2*width: the width-th power is
    # minus one and no smaller positive power reaches one in this interval.
    if (1 << width) % modulus != modulus - 1:
        return False, 0
    payload = _read_fermat_four_anchor()
    admitted = None
    if payload is not None:
        try:
            admitted = decode_fermat_four_anchor(payload)
        except ValueError:
            pass
    if admitted == evidence:
        # The registered export is produced by the checked source theorem.
        # Its identity binds the actual source and signed phase together.
        squares = 0
    else:
        anchor, squares = _pow_mod(evidence.base, 1 << evidence.anchor_level, modulus)
        if anchor != (1 << evidence.phase) % modulus:
            return False, squares
    phase = evidence.phase
    for _ in range(width - 1 - evidence.anchor_level):
        phase = 2 * phase % (2 * width)
    return phase == width, squares


def verifies_fermat_composite(evidence: FermatAnnihilatorEvidence) -> bool:
    """Return whether the supplied bounded evidence proves composite."""
    return check_fermat_annihilator(evidence)[0]
