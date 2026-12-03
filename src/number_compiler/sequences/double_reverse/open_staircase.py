"""The open staircase joined to authenticated double-reversal stations."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.automata.padded_contacts import digit_word
from number_compiler.arithmetic.automata.padded_front import (
    PaddedFront,
    PaddedFrontLaw,
)
from number_compiler.resources.ledger import ResourceLedger

from .padded_collision import padded_cell

_LAW = PaddedFrontLaw(padded_cell, digit_word("51666648"))


@dataclass(frozen=True, slots=True)
class DoubleOpenStaircase:
    """A checked front with the physical C0 alignment of its source."""

    phase: int
    front: PaddedFront

    @property
    def retained_nodes(self) -> int:
        return self.front.retained_nodes

    def read(
        self, pairs: int, raw: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...] | None:
        return _LAW.read(self.front, pairs, raw, count, ledger)


def issue_open_staircase(
    digits: tuple[int, ...],
    phase: int,
    start: int,
    ledger: ResourceLedger,
    owner: int,
    *,
    source: int,
) -> DoubleOpenStaircase | None:
    front = _LAW.issue(
        digits, start, len(digits) - 4, ledger, owner, packed_source=(source, 4)
    )
    return DoubleOpenStaircase(phase, front) if front is not None else None
