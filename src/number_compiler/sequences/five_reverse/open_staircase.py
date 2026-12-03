"""Source-bound leading staircase front for five-reversal station joins."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, ClassVar

from number_compiler.arithmetic.automata.padded_front import (
    PaddedFront,
    PaddedFrontLaw,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

from .padded_edge import five_padded_cell, physical_padded_start

if TYPE_CHECKING:
    from .source_adapter import FiveReverseSource


_FRONT = PaddedFrontLaw(five_padded_cell, bytes((8, 4, 6, 1, 5)))


@dataclass(frozen=True, slots=True)
class FivePaddedFront:
    """A front receipt attached to one literal source and its physical frame."""

    digit_counter: ClassVar[str] = keys.REFLECTED_STRIP_FRONT_DIGIT_HITS
    band_counter: ClassVar[str] = keys.REFLECTED_STRIP_FRONT_BAND_HITS
    source: FiveReverseSource
    width: int
    front: PaddedFront

    @property
    def retained_nodes(self) -> int:
        return 32 + 48 * len(self.front.stations)

    def binding(self) -> tuple[object, ...]:
        return (
            self.source,
            self.width,
            self.front.begin,
            self.front.stations,
            self.front.legs,
            self.front.repeated,
        )

    def read(
        self,
        start: int,
        count: int,
        pairs: int,
        ledger: ResourceLedger,
        scratch_owner: int,
    ) -> tuple[int, ...] | None:
        raw = physical_padded_start(start, count, pairs, self.width, self.front.begin)
        if raw is None:
            return None
        try:
            with ledger.reservation(
                scratch_owner, entries=count + 160, nodes=count + 160
            ):
                return _FRONT.read(self.front, pairs, raw, count, ledger)
        except BlockContextBudgetExceeded:
            return None


def issue_five_open_staircase(
    source: FiveReverseSource,
    digits: bytes,
    begin: int,
    end: int,
    ledger: ResourceLedger,
    owner: int,
) -> FivePaddedFront | None:
    """Check the ordered staircase, stations and all clear joins."""
    front = _FRONT.issue(digits, begin, end, ledger, owner)
    if front is None:
        return None
    return FivePaddedFront(source, len(digits), front)
