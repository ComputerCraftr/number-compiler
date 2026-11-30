"""Certified public demands over the checked source-cycle owner."""

from __future__ import annotations

from collections.abc import Generator
from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.input_validation import require_integer

if TYPE_CHECKING:
    from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm


@dataclass(frozen=True, slots=True)
class CommaTermPayload:
    term: RankFreeCommaTerm

    def __post_init__(self) -> None:
        from number_compiler.sequences.comma.rankfree_query_owner import (
            RankFreeCommaTerm,
        )

        if type(self.term) is not RankFreeCommaTerm:
            raise TypeError("comma payload requires its exact source owner")

    def require_certified(self) -> None:
        self.term.require_certified_public_prefix()

    @property
    def estimated_bit_length(self) -> int:
        # Each legal edge adds between one and 99, independently of branch choice.
        return (20 + 99 * (self.term.index - 1)).bit_length()

    def materialize(self, *, max_bits: int) -> int:
        require_integer(max_bits, "output bit cap", 0)
        self.require_certified()
        return self.term.materialize(max_bits=max_bits)

    def digit(self, index: int) -> int:
        index = require_integer(index, "digit coordinate", 0)
        self.require_certified()
        return self.term.digit(index)

    def iter_digits(self) -> Generator[int, None, None]:
        return self.term.iter_digits()

    def digits(self) -> tuple[int, ...]:
        return tuple(self.iter_digits())
