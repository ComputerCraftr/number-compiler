"""A source repeat whose digit agrees at every possible physical alignment."""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal
from typing import TYPE_CHECKING, ClassVar

from number_compiler.arithmetic.automata.reflected_translation import (
    constant_translates,
    translated_source_range,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys import arithmetic_automata as _policy_keys

if TYPE_CHECKING:
    from .source_adapter import FiveReverseSource, FiveReverseSourceAdapter


@dataclass(frozen=True, slots=True)
class FiveTranslatedRun:
    """The closed uniform strip and its MSD chart coordinates."""

    retained_nodes: ClassVar[int] = 6

    source: FiveReverseSource
    width: int
    begin: int
    end: int
    digit: int

    def read(self, start: int, count: int, pairs: int) -> tuple[int, ...] | None:
        # A reversed nonzero integer has a nonzero units digit. Multiplying
        # it by 5 can give at most one trailing zero. In each pair the next
        # physical LSD aligns to the intermediate leading edge. It moves at
        # most one column left (trim) or right (multiply carry).
        chart = self.width - 1 - start
        interval = translated_source_range(
            chart - pairs - count + 1, chart + pairs, pairs, self.begin, self.end
        )
        if interval is None:
            return None
        # Every allowed alignment reaches the same nonzero coefficient.
        # This also proves each demanded column belongs to the physical word.
        return (self.digit,) * count


def issue_five_translated_run(
    adapter: FiveReverseSourceAdapter, scratch_owner: int
) -> FiveTranslatedRun | None:
    """Check one source repeat, with an exact fallback on refusal."""
    term = adapter.term
    seed = adapter.source.seed
    ticks = term.generation
    width_bound = (seed.bit_length() * 30103 + 99999) // 100000
    if ticks < 64 or ticks % 2 or width_bound <= 2 * ticks or seed % 100 == 0:
        return None
    ledger = adapter.ledger
    reserved = 5 * width_bound + 16
    try:
        with ledger.reservation(scratch_owner, entries=6, nodes=reserved):
            word = format(Decimal(seed), "f").encode("ascii")
            ledger.bump(_policy_keys.REFLECTED_STRIP_GUARD_SOURCE_DIGITS, len(word))
            if 4 * (len(word) + ticks) > term.max_state_bits:
                ledger.bump(_policy_keys.REFLECTED_STRIP_GUARD_REFUSALS)
                return None
            middle = len(word) // 2
            marker = word[middle : middle + 1]
            digit = word[middle] - 48
            begin = len(word[:middle].rstrip(marker))
            end = len(word) - len(word[middle:].lstrip(marker))
            if digit and end - begin > 2 * ticks and constant_translates(5, digit):
                ledger.reserve(
                    scratch_owner, entries=1, nodes=FiveTranslatedRun.retained_nodes
                )
                ledger.bump(_policy_keys.REFLECTED_STRIP_GUARD_ADMISSIONS)
                return FiveTranslatedRun(adapter.source, len(word), begin, end, digit)
    except BlockContextBudgetExceeded:
        ledger.bump(_policy_keys.REFLECTED_STRIP_GUARD_BUDGET_REFUSALS)
    ledger.bump(_policy_keys.REFLECTED_STRIP_GUARD_REFUSALS)
    return None
