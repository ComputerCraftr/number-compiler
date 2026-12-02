"""The open staircase joined to two authenticated double-reversal stations."""

from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar

from number_compiler.arithmetic.automata.padded_contacts import digit_word
from number_compiler.arithmetic.automata.padded_front import (
    PaddedFront,
    PaddedFrontLaw,
)
from number_compiler.resources.ledger import ResourceLedger

from .padded_collision import _g

_LAW = PaddedFrontLaw(_g, digit_word("51666648"))


@dataclass(frozen=True, slots=True)
class DoubleOpenStaircase:
    """A checked front with the physical C0 alignment of its source."""

    retained_nodes: ClassVar[int] = 128
    phase: int
    front: PaddedFront

    def read(
        self, pairs: int, raw: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...] | None:
        return _LAW.read(self.front, pairs, raw, count, ledger)


def issue_open_staircase(
    digits: tuple[int, ...],
    phase: int,
    start: int,
    ledger: ResourceLedger,
) -> DoubleOpenStaircase | None:
    front = _LAW.issue(digits, start, len(digits) - 4, ledger)
    return DoubleOpenStaircase(phase, front) if front is not None else None
