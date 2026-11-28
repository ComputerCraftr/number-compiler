"""Demand a monotone prefix from a retained, source-bound reciprocal window.

The cursor is a physical source coordinate, not a semantic action ID. The
window reservation and epoch belong to the existing ordered-block owner.
Opening the window authenticates geometry, not its unrequested continuant.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.ordered_matrix import Matrix2, MatrixEntries

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlock,
        Pow5OrderedBlockSource,
    )


def denominator_target(horizon: int) -> int:
    """Necessary q(q+r) for a positive CF cylinder surviving horizon."""
    gain: int = 3**horizon
    return ((2 * gain - 1) >> horizon) + 1


def safe_take(prefix: Matrix2, capacity: int, target: int) -> int:
    """Never cross the first potentially decisive coefficient.

    For positive coefficients at most 10 and q>=r>=0, each factor
    q and q+r grows by at most 11. Use the bit bound 121<128, without
    extra large-integer products. No candidate letters are read. The
    caller must supply its actual committed exact continuant.
    """
    q, r, _, _ = prefix.entries
    gap = target.bit_length() - 1 - q.bit_length() - (q + r).bit_length()
    return min(capacity, max(1, gap // 7 + 1))


@dataclass(frozen=True, slots=True)
class PrefixSlice:
    """Only the selected interval is folded; the rest is not published."""

    block: Pow5OrderedBlock
    start: int
    coefficient_count: int
    _entries: MatrixEntries
    at_window_end: bool

    @property
    def product(self) -> Matrix2:
        _ = self.block.coefficient_count  # authenticate the still-live source epoch
        return Matrix2(self._entries)

    def segment(self, start: int, length: int) -> Matrix2:
        require_integer(start, "prefix slice start", 0, self.coefficient_count)
        require_integer(
            length, "prefix slice length", 0, self.coefficient_count - start
        )
        return self.block.segment(self.start + start, length)


class ReciprocalPrefixCursor:
    """Keep one bounded geometry window across successive prefix demands."""

    def __init__(self, source: Pow5OrderedBlockSource, horizon: int) -> None:
        self.source = source
        self.target = denominator_target(horizon)
        self.window: Pow5OrderedBlock | None = None
        self.position = 0
        self.capacity = 0

    def next_slice(
        self, rows: int, limit: int, prefix: Matrix2
    ) -> PrefixSlice | Pow5OrderedBlock:
        demand = safe_take(prefix, limit, self.target)
        if self.window is None or self.position == self.capacity:
            window = self.source.next_block(rows, limit, prefix_limit=demand)
            self.capacity = window.coefficient_count
            self.window = window
            self.position = 0
        assert self.window is not None
        length = min(demand, self.capacity - self.position)
        if self.position == 0 and length == self.capacity:
            self.position = length
            return self.window
        product = self.window.segment(self.position, length)
        block = PrefixSlice(
            self.window,
            self.position,
            length,
            product.entries,
            self.position + length == self.capacity,
        )
        self.position += length
        return block
