"""Bounded physical entry to an already checked xor2 source action."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.fields.radix import reverse_radix_integer
from number_compiler.resources.ledger import ResourceLedger

from .fixed_chart import issue_fixed_chart
from .growing_cartier import (
    GrowingCartierSource,
    growing_cartier_admission_nodes,
    issue_growing_cartier,
)
from .padded_pair import PaddedPairSource

# This is an admission-work limit. A request outside it uses its existing path.
_MAX_ENTRY_STEPS = 32
_ENTRY_STEPS = "xor_rev8_chart_entry_steps"
_ENTRY_DIGITS = "xor_rev8_chart_entry_digits"


@dataclass(frozen=True, slots=True)
class AnchoredXor2Source:
    """A checked source with its physical entry clock."""

    seed: int
    entry: int
    source: GrowingCartierSource | PaddedPairSource

    def binding(self) -> tuple[object, ...]:
        return self.seed, self.entry, self.source.binding()

    @property
    def retained_nodes(self) -> int:
        return self.source.retained_nodes + 2

    def bit_length(self, index: int) -> int:
        if index < self.entry:
            raise ValueError("query precedes the admitted source")
        return self.source.bit_length(index - self.entry)

    def band_nodes(self, count: int, coordinate_bits: int = 0) -> int:
        if isinstance(self.source, GrowingCartierSource):
            return self.source.band_nodes(count, coordinate_bits)
        return 2 * count

    def band(
        self, index: int, start: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...]:
        if index < self.entry:
            raise ValueError("query precedes the admitted source")
        return self.source.band(index - self.entry, start, count, ledger)


def issue_anchored_xor2(
    seed: int,
    max_steps: int,
    max_state_bits: int,
    ledger: ResourceLedger,
    scratch: int,
    owner: int,
) -> AnchoredXor2Source | None:
    """Check a bounded physical prefix and issue an independently guarded anchor."""
    value = seed
    for entry in range(1, min(max_steps, _MAX_ENTRY_STEPS) + 1):
        width = max(1, (value.bit_length() + 2) // 3)
        with ledger.reservation(scratch, nodes=2 * width + 8):
            value ^= 2 * reverse_radix_integer(value, 8)
            ledger.bump(_ENTRY_STEPS)
            ledger.bump(_ENTRY_DIGITS, width)
            if value.bit_length() > max_state_bits:
                return None
            if value == 0:
                return None
            next_width = (value.bit_length() + 2) // 3
            leading = value >> (3 * (next_width - 1))
            if value & 4 and not leading & 2:
                with ledger.reservation(
                    scratch, nodes=growing_cartier_admission_nodes(next_width)
                ):
                    growing = issue_growing_cartier(value)
                    if growing is not None:
                        anchored = AnchoredXor2Source(seed, entry, growing)
                        ledger.reserve(owner, entries=1, nodes=anchored.retained_nodes)
                        return anchored
            if not value & 4:
                with ledger.reservation(scratch, nodes=next_width + 8):
                    fixed = issue_fixed_chart(value, max_state_bits, ledger)
                    if fixed is not None:
                        anchored = AnchoredXor2Source(seed, entry, fixed)
                        ledger.reserve(owner, entries=1, nodes=anchored.retained_nodes)
                        return anchored
    return None
