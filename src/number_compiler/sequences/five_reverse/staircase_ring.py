"""Physical five-reversal cuts backed by the shared staircase ring."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, ClassVar

from number_compiler.arithmetic.automata.staircase_ring import (
    StaircaseSource,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

from .padded_edge import physical_padded_start

if TYPE_CHECKING:
    from .source_adapter import FiveReverseSource


@dataclass(frozen=True, slots=True)
class FivePaddedStaircase:
    """An owned periodic strip with a checked physical units edge."""

    retained_nodes: ClassVar[int] = 20
    digit_counter: ClassVar[str] = keys.REFLECTED_STRIP_STAIRCASE_DIGIT_HITS
    band_counter: ClassVar[str] = keys.REFLECTED_STRIP_STAIRCASE_BAND_HITS
    source: FiveReverseSource
    width: int
    begin: int
    staircase: StaircaseSource
    pairs: int
    word: bytes

    def binding(self) -> tuple[object, ...]:
        return (
            self.source,
            self.width,
            self.begin,
            self.staircase,
            self.pairs,
            self.word,
        )

    def read(
        self,
        start: int,
        count: int,
        pairs: int,
        ledger: ResourceLedger,
        scratch_owner: int,
    ) -> tuple[int, ...] | None:
        raw = physical_padded_start(start, count, pairs, self.width, self.begin)
        if pairs != self.pairs or raw is None or raw - 2 * pairs < self.begin:
            return None
        try:
            with ledger.reservation(
                scratch_owner, entries=count + 30, nodes=count + 30
            ):
                # Reflection conjugates the five-reversal centered action to
                # the inverse double-reversal action. The physical staircase
                # is the digit complement of the ring's starting word.
                first = raw - pairs - self.begin + self.staircase.rotation
                return tuple(9 - self.word[(first + j) % 10] for j in range(count))
        except BlockContextBudgetExceeded:
            return None
