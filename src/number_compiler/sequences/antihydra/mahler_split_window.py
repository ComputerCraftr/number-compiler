"""Bounded exact split-window enumeration for finite Mahler safety.

This enumerates admissible parity words, not all seed residues. A caller must
supply explicit bounds for the number of words and reported candidates.
"""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from sys import getsizeof

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.consumer_pullback import (
    HalfOpenInterval as Interval,
)
from number_compiler.sequences.antihydra.mahler_source_actions import (
    MAX_MAHLER_SOURCE_EXTENT,
)


@dataclass(frozen=True, slots=True)
class MahlerFiniteSafetyProjection:
    """Source-bound finite action and its available fractional interval."""

    steps: int
    source_modulus: int
    source_residue: int
    weighted_innovation: int
    gain: int
    admitted_interval: Interval | None
    complete: bool


@dataclass(frozen=True, slots=True)
class _Word:
    innovation: int
    upper: int


def _words(length: int, cap: int) -> list[_Word]:
    words = [_Word(0, 1)]
    for step in range(length):
        scale = 1 << (step + 1)
        following = []
        for word in words:
            for bit in (0, 1):
                upper = min(scale, 3 * word.upper - bit * scale)
                if upper > 0:
                    following.append(
                        _Word(3 * word.innovation + bit * (1 << step), upper)
                    )
                    if len(following) > cap:
                        raise BlockContextBudgetExceeded("Mahler word budget exceeded")
        words = following
    return words


class SplitWindowIndex:
    """Reusable exact finite-word index, bounded by caller word capacity."""

    def __init__(self, depth: int, split: int, *, max_words: int) -> None:
        if any(type(v) is not int for v in (depth, split, max_words)):
            raise TypeError("index parameters must be integers")
        if not 0 <= split <= depth or max_words < 1:
            raise ValueError("invalid split-window geometry or budget")
        if depth > MAX_MAHLER_SOURCE_EXTENT:
            raise BlockContextBudgetExceeded("Mahler source extent exceeds hard limit")
        self.depth, self.split = depth, split
        self.left = tuple(_words(split, max_words))
        right_length = depth - split
        modulus = 1 << right_length
        inverse = pow(3, -depth, modulus)
        right = _words(right_length, max_words)
        self.entries = tuple(
            sorted(((inverse * w.innovation) % modulus, w.innovation) for w in right)
        )
        self.size = 1
        while self.size < len(self.entries):
            self.size *= 2
        infinity = 3**right_length + 1
        self.tree = [infinity] * (2 * self.size)
        for index, (_, value) in enumerate(self.entries):
            self.tree[self.size + index] = value
        for index in range(self.size - 1, 0, -1):
            self.tree[index] = min(self.tree[2 * index], self.tree[2 * index + 1])
        self.tree = tuple(self.tree)
        self.values = tuple(v for v, _ in self.entries)
        # Shallow container and uniquely owned value sizes; shared references in
        # tree and values are deliberately counted once in entries.
        self.retained_bytes = (
            getsizeof(self.left)
            + sum(
                getsizeof(w) + getsizeof(w.innovation) + getsizeof(w.upper)
                for w in self.left
            )
            + getsizeof(self.entries)
            + sum(
                getsizeof(e) + getsizeof(e[0]) + getsizeof(e[1]) for e in self.entries
            )
            + getsizeof(self.tree)
            + getsizeof(self.values)
            + getsizeof(infinity)
        )
        self.last_nodes = 0
        self.last_candidates = 0
        self._binding = (
            depth,
            split,
            id(self.left),
            id(self.entries),
            id(self.tree),
            id(self.values),
            self.size,
        )

    def seeds(self, bits: int, *, max_candidates: int) -> tuple[int, ...]:
        """Return positive seeds below 2**bits with nonempty finite guard."""
        if self._binding != (
            self.depth,
            self.split,
            id(self.left),
            id(self.entries),
            id(self.tree),
            id(self.values),
            self.size,
        ):
            raise ValueError("altered Mahler split-window index")
        if type(bits) is not int or type(max_candidates) is not int:
            raise TypeError("query parameters must be integers")
        if not self.split <= bits <= self.depth or max_candidates < 0:
            raise ValueError("invalid split-window query")
        depth, split = self.depth, self.split
        right_length = depth - split
        modulus = 1 << right_length
        entries, values, tree, size, left = (
            self.entries,
            self.values,
            self.tree,
            self.size,
            self.left,
        )
        self.last_nodes = 0
        self.last_candidates = 0
        results: list[int] = []
        candidates = 0
        mask = (1 << depth) - 1
        inv_left = pow(3, -split, 1 << depth)
        for word in left:
            u = (-inv_left * word.innovation) & mask
            high = u >> split
            distance = 1 << (bits - split)
            start = (high - distance + 1) % modulus
            end = high % modulus
            ranges = (
                [(start, end)] if start <= end else [(start, modulus - 1), (0, end)]
            )
            cutoff = (3**right_length * word.upper - 1) // (2 * (1 << split))
            for low, high_end in ranges:
                lo, hi = bisect_left(values, low), bisect_right(values, high_end)
                stack = [(1, 0, size)]
                while stack:
                    node, a, b = stack.pop()
                    self.last_nodes += 1
                    if b <= lo or a >= hi or tree[node] > cutoff:
                        continue
                    if b - a == 1:
                        candidates += 1
                        if candidates > max_candidates:
                            raise BlockContextBudgetExceeded(
                                "Mahler candidate budget exceeded"
                            )
                        seed = (u - (entries[a][0] << split)) & mask
                        if 0 < seed < 1 << bits:
                            results.append(seed)
                    else:
                        mid = (a + b) // 2
                        stack.extend(((node * 2 + 1, mid, b), (node * 2, a, mid)))
        self.last_candidates = candidates
        return tuple(sorted(results))


def split_window_seeds(
    bits: int, depth: int, split: int, *, max_words: int, max_candidates: int
) -> tuple[int, ...]:
    """Issue a bounded finite query with a fresh index."""
    return SplitWindowIndex(depth, split, max_words=max_words).seeds(
        bits, max_candidates=max_candidates
    )
