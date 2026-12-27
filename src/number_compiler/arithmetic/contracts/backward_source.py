"""The past supplied to an ordinary radix-marked source."""

from enum import StrEnum


class BackwardSource(StrEnum):
    INVERSE_RESIDUE = "inverse_residue"
    COMPLEMENT_REFLECTED = "complement_reflected"
    ZERO_PADDED = "zero_padded"
