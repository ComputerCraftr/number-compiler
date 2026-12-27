"""Bounded primality demand on Rule 60 and Rule 90 Lucas words."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Literal

from number_compiler.arithmetic.automata.lucas_rank import (
    MaskedFace,
    iter_lucas_fermat_indices,
)
from number_compiler.sequences.power_numbers.numbers import FermatNumberSpec

if TYPE_CHECKING:
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler


@dataclass(frozen=True, slots=True)
class LucasWordPrimality:
    """Source-bound decision with a symbolic or independently checked factor."""

    source: MaskedFace
    status: Literal["unit", "prime", "composite", "unknown"]
    method: str
    factor: FermatNumberSpec | int | None = None
    offset: int = 1

    @property
    def rule(self) -> Literal["rule60", "rule90"]:
        """Identify the adjacent or spaced forward source."""
        return "rule60" if self.offset == 0 else "rule90"


def lucas_word_primality(
    face: MaskedFace,
    *,
    offset: int = 1,
    max_candidate_bits: int = 65,
    compiler: CanonicalSequenceCompiler | None = None,
) -> LucasWordPrimality:
    """Classify the unshifted packed source without materializing its row.

    The spaced (offset 1) and half-spaced (offset 0) Lucas words are the
    product of F_(i+offset) for each set bit i of the source index.
    Two selected factors certify a proper product;
    a single selected factor needs the independent Fermat theorem owner.
    """
    if type(face) is not MaskedFace or face.fixed:
        raise ValueError("Lucas source requires an unshifted masked face")
    if type(offset) is not int or offset not in (0, 1):
        raise ValueError("Lucas spacing offset must be 0 or 1")
    if type(max_candidate_bits) is not int or max_candidate_bits < 1:
        raise ValueError("max_candidate_bits must be a positive exact integer")
    index = face.free
    if not index:
        return LucasWordPrimality(face, "unit", "empty-factor-product", offset=offset)
    fermat_index = next(
        iter_lucas_fermat_indices(face, offset=offset, max_indices=index.bit_count())
    )
    if index & (index - 1):
        return LucasWordPrimality(
            face,
            "composite",
            "ordered-fermat-factor-product",
            FermatNumberSpec(fermat_index),
            offset,
        )
    candidate = FermatNumberSpec(fermat_index)
    if candidate.bit_length_extent > max_candidate_bits:
        return LucasWordPrimality(
            face, "unknown", "fermat-candidate-budget", offset=offset
        )
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler

    owner = CanonicalSequenceCompiler() if compiler is None else compiler
    if type(owner) is not CanonicalSequenceCompiler:
        raise ValueError("invalid special theorem owner")
    resolution = owner.resolve_special_theorem(
        "fermat", fermat_index, max_candidate_bits=max_candidate_bits
    )
    failure = resolution.source_guard.failure_bit
    status: Literal["unknown", "composite", "prime"] = (
        "unknown" if failure is None else "composite" if failure else "prime"
    )
    return LucasWordPrimality(
        face, status, resolution.projection_method, resolution.factor_witness, offset
    )
