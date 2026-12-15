"""Bounded sorted cyclic sums used when joining finite Mahler word quarters.

The caller retains and authenticates its quarter words and performs the strict
fractional splice. This stream preserves every pair, including equal sums.
"""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterator
from heapq import heappop, heappush
from itertools import chain, pairwise
from typing import NamedTuple

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.antihydra.mahler_source_actions import (
    MAX_MAHLER_SOURCE_EXTENT,
)

from .mahler_split_window import FiniteWord


class PairSum(NamedTuple):
    value: int
    left_index: int
    right_index: int


def cyclic_pair_stream(
    left: tuple[int, ...],
    right: tuple[int, ...],
    modulus: int,
    *,
    max_heap: int,
    max_pairs: int,
    stats: QuarterStats | None = None,
) -> Iterator[PairSum]:
    """Yield every ordered pair in nondecreasing cyclic-sum order.

    Each heap row starts at its wrap point and cycles once through the sorted
    right input. The heap holds at most one pending value per left element.
    """
    if type(modulus) is not int or modulus <= 0:
        raise ValueError("positive cyclic modulus required")
    if type(left) is not tuple or type(right) is not tuple:
        raise TypeError("cyclic source keys must be immutable tuples")
    if (
        type(max_heap) is not int
        or type(max_pairs) is not int
        or min(max_heap, max_pairs) < 0
    ):
        raise ValueError("invalid cyclic stream budget")
    if any(type(x) is not int or not 0 <= x < modulus for x in chain(left, right)):
        raise ValueError("foreign cyclic source key")
    if any(a > b for a, b in pairwise(right)):
        raise ValueError("right source keys must be sorted")
    if len(left) > max_heap or len(left) * len(right) > max_pairs:
        raise BlockContextBudgetExceeded("cyclic pair stream exceeds budget")
    heap: list[tuple[int, int, int, int]] = []
    count = len(right)
    if not count:
        return
    for i, value in enumerate(left):
        start = bisect_left(right, modulus - value) % count
        heappush(heap, ((value + right[start]) % modulus, i, start, 0))
        if stats is not None:
            stats.heap_pushes += 1
    while heap:
        value, i, j, visited = heappop(heap)
        if stats is not None:
            stats.heap_pops += 1
        yield PairSum(value, i, j)
        if visited + 1 < count:
            nxt = (j + 1) % count
            heappush(heap, ((left[i] + right[nxt]) % modulus, i, nxt, visited + 1))
            if stats is not None:
                stats.heap_pushes += 1


class QuarterStats:
    """Counters include rejected source pairs as well as emitted words."""

    def __init__(self) -> None:
        self.pairs = 0
        self.accepted = 0
        self.peak_heap = 0
        self.right_entries = 0
        self.heap_pushes = 0
        self.heap_pops = 0


def quarter_half_stream(
    left: tuple[FiniteWord, ...],
    right: tuple[FiniteWord, ...],
    left_steps: int,
    right_steps: int,
    modulus: int,
    coefficient: int,
    *,
    max_heap: int,
    max_pairs: int,
    stats: QuarterStats,
    key_shift: int = 0,
) -> Iterator[tuple[int, FiniteWord]]:
    """Stream source-ordered half words by the requested modular coordinate.

    Inputs must be issued by the finite word source. A strict empty fractional
    intersection is refused before a candidate is yielded. Caller owns input,
    source authentication and charging the heap and sorted right-key buffer.
    """
    if any(type(x) is not int or x < 0 for x in (left_steps, right_steps)):
        raise ValueError("invalid quarter extent")
    if left_steps + right_steps > MAX_MAHLER_SOURCE_EXTENT:
        raise BlockContextBudgetExceeded("Mahler source extent exceeds hard limit")
    if (
        type(stats) is not QuarterStats
        or type(coefficient) is not int
        or type(key_shift) is not int
    ):
        raise TypeError("invalid quarter stream binding")
    if type(left) is not tuple or type(right) is not tuple:
        raise TypeError("quarter words require immutable sources")
    if any(
        type(w) is not FiniteWord or w.innovation < 0 or w.upper <= 0
        for w in chain(left, right)
    ):
        raise ValueError("invalid source word")
    if type(modulus) is not int or modulus <= 0:
        raise ValueError("positive cyclic modulus required")
    if (
        type(max_heap) is not int
        or type(max_pairs) is not int
        or min(max_heap, max_pairs) < 0
    ):
        raise ValueError("invalid cyclic stream budget")
    if len(left) > max_heap or len(left) * len(right) > max_pairs:
        raise BlockContextBudgetExceeded("cyclic pair stream exceeds budget")
    gain = 3**right_steps
    shift = 1 << left_steps
    keyed = sorted(
        ((coefficient * shift * w.innovation) % modulus, i) for i, w in enumerate(right)
    )
    right_keys = tuple(key for key, _ in keyed)
    left_keys = tuple(
        (coefficient * gain * w.innovation + key_shift) % modulus for w in left
    )
    stats.right_entries = len(keyed)
    stats.peak_heap = len(left) if right else 0
    for pair in cyclic_pair_stream(
        left_keys,
        right_keys,
        modulus,
        max_heap=max_heap,
        max_pairs=max_pairs,
        stats=stats,
    ):
        stats.pairs += 1
        a, b = left[pair.left_index], right[keyed[pair.right_index][1]]
        upper = min(shift * b.upper, gain * a.upper - 2 * shift * b.innovation)
        if upper > 0:
            stats.accepted += 1
            yield (
                pair.value,
                FiniteWord(gain * a.innovation + shift * b.innovation, upper),
            )
