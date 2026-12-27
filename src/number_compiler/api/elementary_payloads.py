"""Payloads for closed-form elementary number families."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.lucas_rank import (
    MaskedFace,
    iter_lucas_fermat_indices,
    rule90_source_point,
)
from number_compiler.arithmetic.contracts.exact_tree_context import source_reads_only
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.symbolic_extent import Extent

if TYPE_CHECKING:
    from number_compiler.sequences.power_numbers.numbers import (
        FermatNumberSpec,
        MersenneNumberSpec,
    )


@dataclass(frozen=True, slots=True)
class FermatTermPayload:
    spec: FermatNumberSpec

    @property
    def estimated_bit_length(self) -> Extent:
        return self.spec.bit_length_extent

    @source_reads_only
    def digit(self, index: int) -> int:
        index = require_integer(index, "digit coordinate")
        if index < 0 or not self.spec.bit_length_extent.contains_index(index):
            raise IndexError(index)
        return int(index == 0 or self.spec.exponent_extent == index)

    def materialize(self, *, max_bits: int) -> int:
        return self.spec.materialize(max_bits=max_bits)


@dataclass(frozen=True, slots=True)
class MersenneTermPayload:
    spec: MersenneNumberSpec

    @property
    def estimated_bit_length(self) -> int:
        return self.spec.bit_length

    @source_reads_only
    def digit(self, index: int) -> int:
        index = require_integer(index, "digit coordinate")
        if not 0 <= index < self.spec.bit_length:
            raise IndexError(index)
        return 1

    def materialize(self, *, max_bits: int) -> int:
        return self.spec.materialize(max_bits=max_bits)


@dataclass(frozen=True, slots=True)
class LucasWordPayload:
    """Forward Lucas source, with exact bounded lowering only on demand."""

    index: int
    spacing: int
    face: MaskedFace = field(init=False, repr=False)

    def __post_init__(self) -> None:
        require_integer(self.index, "Lucas generation", 0)
        if type(self.spacing) is not int or self.spacing not in (1, 2):
            raise ValueError("invalid Lucas spacing")
        if self.index.bit_length() > 4096:
            raise ValueError("Lucas source exceeds 4096 bits")
        object.__setattr__(self, "face", MaskedFace(self.index))

    @property
    def estimated_bit_length(self) -> int:
        return self.spacing * self.index + 1

    @source_reads_only
    def digit(self, index: int) -> int:
        index = require_integer(index, "digit coordinate")
        if not 0 <= index < self.estimated_bit_length:
            raise IndexError(index)
        coordinate, remainder = divmod(index, self.spacing)
        return rule90_source_point(self.face, 2 * coordinate) if remainder == 0 else 0

    def materialize(self, *, max_bits: int) -> int:
        max_bits = require_integer(max_bits, "output bit cap", 0)
        if self.estimated_bit_length > max_bits:
            raise ValueError("Lucas word exceeds output bit cap")
        product = 1
        for label in iter_lucas_fermat_indices(
            self.face, offset=self.spacing - 1, max_indices=self.index.bit_count()
        ):
            product *= 1 + (1 << (1 << label))
        return product


@dataclass(frozen=True, slots=True)
class ScalarTermPayload:
    value: int

    def __post_init__(self) -> None:
        require_integer(self.value, "scalar term", 0)

    @property
    def estimated_bit_length(self) -> int:
        return max(1, int(self.value).bit_length())

    def materialize(self, *, max_bits: int) -> int:
        max_bits = require_integer(max_bits, "output bit cap", 0)
        if self.estimated_bit_length > max_bits:
            raise ValueError((self.estimated_bit_length, max_bits))
        return int(self.value)


__all__ = [
    "FermatTermPayload",
    "MersenneTermPayload",
    "LucasWordPayload",
    "ScalarTermPayload",
]
