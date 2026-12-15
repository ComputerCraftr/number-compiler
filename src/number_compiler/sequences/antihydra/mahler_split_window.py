"""Bounded exact split-window enumeration for finite Mahler safety.

This enumerates admissible parity words, not all seed residues. A caller must
supply explicit bounds for the number of words and reported candidates.
"""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from sys import getsizeof
from typing import NamedTuple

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


class _Word(NamedTuple):
    innovation: int
    upper: int


def _words(length: int, cap: int) -> tuple[tuple[_Word, ...], int]:
    """The reachable normalized fractional outputs are [0, upper / 2^step).

    Each branch begins at the preimage of zero. Intersect its open upper
    bound with the prior image before taking the next affine image. A tie
    at the lower bound produces an empty cylinder.
    """
    from .mahler_joint_future import MahlerJointFutureAction

    branches: list[tuple[int, int, int, int]] = []
    for bit in (0, 1):
        step = MahlerJointFutureAction.bit(bit)
        lo, hi = step.guard.lower, step.guard.upper
        gain, c = step.gain, step.innovation
        if gain * lo.numerator != c * lo.denominator or step.source_modulus != 2:
            raise ValueError("unsupported fractional branch chart")
        branches.append(
            (gain, c, gain * hi.numerator - c * hi.denominator, hi.denominator)
        )

    words = [_Word(0, 1)]
    visited = 0
    for depth in range(length):
        scale = 1 << (depth + 1)
        following: list[_Word] = []
        for gain, c, top, denominator in branches:
            ceiling, rest = divmod(top * scale, denominator)
            if rest:
                raise ValueError("non-dyadic image of the fractional guard")
            visited += len(words)
            for word in words:
                upper = min(ceiling, gain * word.upper - c * scale)
                if upper > 0:
                    if len(following) >= cap:
                        raise BlockContextBudgetExceeded("Mahler word budget exceeded")
                    following.append(
                        _Word(gain * word.innovation + (c << depth), upper)
                    )
        words = following
    return tuple(words), visited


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
        self.left, self.setup_branches = _words(split, max_words)
        right_length = depth - split
        modulus = 1 << right_length
        inverse = pow(3, -depth, modulus)
        if right_length == split:
            right = self.left
        else:
            right, extra = _words(right_length, max_words)
            self.setup_branches += extra
        self.entries = tuple(
            sorted(((inverse * w.innovation) % modulus, w.innovation) for w in right)
        )
        self.size = 1
        while self.size < len(self.entries):
            self.size *= 2
        infinity = 3**right_length + 1
        tree = [infinity] * (2 * self.size)
        for index, (_, value) in enumerate(self.entries):
            tree[self.size + index] = value
        for index in range(self.size - 1, 0, -1):
            tree[index] = min(tree[2 * index], tree[2 * index + 1])
        self.tree = tuple(tree)
        self.values = tuple(v for v, _ in self.entries)
        # Conservative retained payload estimate. Aliased small integers can
        # be counted repeatedly, while shared references in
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
            self.size,
            self.left,
            self.entries,
            self.tree,
            self.values,
        )

    def seeds(
        self, bits: int, *, max_candidates: int, max_nodes: int | None = None
    ) -> tuple[int, ...]:
        """Positive seeds below 2**bits. The candidate budget includes zero.

        For left innovation C, put U=-C/3^split modulo 2^depth. The seed
        is U-2^split*v where v is the indexed right innovation / 3^depth.
        Its upper bits fit exactly on a circular interval ending at U>>split.
        A subtree can contribute only if its minimum right innovation is
        strictly below 3^right_length times the left fractional output limit.
        """
        depth, split, size, left, entries, tree, values = self._binding
        if (
            self.depth is not depth
            or self.split is not split
            or self.size is not size
            or self.left is not left
            or self.entries is not entries
            or self.tree is not tree
            or self.values is not values
        ):
            raise ValueError("altered Mahler split-window index")
        if type(bits) is not int or type(max_candidates) is not int:
            raise TypeError("query parameters must be integers")
        if max_nodes is not None and (type(max_nodes) is not int or max_nodes < 0):
            raise ValueError("invalid Mahler range node budget")
        if not self.split <= bits <= self.depth or max_candidates < 0:
            raise ValueError("invalid split-window query")
        right_length = depth - split
        modulus = 1 << right_length
        gain = 3**right_length
        distance = 1 << (bits - split)
        self.last_nodes = 0
        self.last_candidates = 0
        results: list[int] = []
        mask = (1 << depth) - 1
        inv_left = pow(3, -split, 1 << depth)
        for word in left:
            u = (-inv_left * word.innovation) & mask
            high = u >> split
            start = (high - distance + 1) % modulus
            end = high % modulus
            ranges = (
                [(start, end)] if start <= end else [(start, modulus - 1), (0, end)]
            )
            cutoff = (gain * word.upper - 1) // (2 * (1 << split))
            for low, high_end in ranges:
                lo, hi = bisect_left(values, low), bisect_right(values, high_end)
                stack = [(1, 0, size)]
                while stack:
                    node, a, b = stack.pop()
                    if max_nodes is not None and self.last_nodes >= max_nodes:
                        raise BlockContextBudgetExceeded(
                            "Mahler range node budget exceeded"
                        )
                    self.last_nodes += 1
                    if b <= lo or a >= hi or tree[node] > cutoff:
                        continue
                    if b - a == 1:
                        if self.last_candidates >= max_candidates:
                            raise BlockContextBudgetExceeded(
                                "Mahler candidate budget exceeded"
                            )
                        self.last_candidates += 1
                        seed = (u - (entries[a][0] << split)) & mask
                        if 0 < seed < 1 << bits:
                            results.append(seed)
                    else:
                        mid = (a + b) // 2
                        stack.extend(((node * 2 + 1, mid, b), (node * 2, a, mid)))
        return tuple(sorted(results))


def bounded_word_capacity(depth: int, split: int, limit: int) -> tuple[int, int]:
    """Count setup branches and size the largest half before allocating words.

    On the greedy boundary, a smaller digit resets to the whole interval.
    Count its arbitrary suffix by length. The equal prefix contributes one.
    Equality at the open upper endpoint cannot start a new upper branch.
    """
    if any(type(v) is not int for v in (depth, split, limit)) or not (
        0 <= split <= depth <= MAX_MAHLER_SOURCE_EXTENT and 1 <= limit <= 1_000_000
    ):
        raise ValueError("invalid finite window budget or geometry")
    lengths = {split, depth - split}
    reset: list[int] = []
    sizes = [1]
    upper = 1
    work = 0
    for step in range(1, max(lengths) + 1):
        work += 2 * sizes[-1] * sum(length >= step for length in lengths)
        if work > limit:
            raise BlockContextBudgetExceeded("split setup exceeds --max-observer-terms")
        upper *= 3
        if upper > 1 << step:
            reset.append(step)
            upper -= 1 << step
        sizes.append(1 + sum(sizes[step - i] for i in reset))
    return sizes[-1], work
