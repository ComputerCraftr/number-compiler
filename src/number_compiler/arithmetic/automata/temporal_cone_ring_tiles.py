"""Certified periodic tile coordinates for one-sided finite H cones.

A tile of length 2**level tagged (u,a) denotes exactly its finite window of
R_a(u).  No claim is made about the external physical word. A middle cone
uses only this window, so its output may be calculated in the periodic ring
with the correct left-halo displacement. Adjacent compatible tags propagate
through ordinary exact tile interning. The tags are optional proof shortcuts,
not identities for arbitrary finite words.
"""

from __future__ import annotations

from collections.abc import Callable

from .cyclic_word_power import CyclicWordPower, Ring, RingAction, canonical_ring
from .temporal_cone_periodic import ScratchReservation


class RingTileCoordinates:
    """Per-cone-owner, ledgered periodic tile proofs and canonical inlets."""

    def __init__(
        self,
        scratch: ScratchReservation,
        power: CyclicWordPower,
        pair: Callable[[int, int], int],
    ) -> None:
        self.scratch = scratch
        self.power = power
        self._pair = pair
        self.tags: dict[int, RingAction] = {}
        self.inlets: dict[tuple[Ring, int, int], int] = {}
        self.enabled = False
        self.shortcuts = 0
        self.retained_nodes = 0

    def _tag(self, tile: int, word: Ring, phase: int) -> None:
        charge = 2 + len(word)
        if tile not in self.tags and self.scratch.try_acquire(1, charge):
            self.tags[tile] = word, phase
            self.retained_nodes += charge

    def join(self, result: int, left: int, right: int, level: int) -> None:
        if not self.enabled or result in self.tags:
            return
        first = self.tags.get(left)
        second = self.tags.get(right)
        if first is None or second is None:
            return
        word, phase = first
        if second == (word, (phase + (1 << level)) % len(word)):
            self._tag(result, word, phase)

    def tile(
        self,
        word: Ring,
        phase: int,
        level: int,
    ) -> int:
        """Construct a dyadic inlet from its ring coordinate, not its copies."""
        word, phase = canonical_ring(word, phase)
        root = word, phase, level
        known = self.inlets.get(root)
        if known is not None:
            if self.enabled and (1 << level) >= len(word):
                self._tag(known, word, phase)
            return known
        # The live worklist follows the dyadic split tree, never the row.
        # Local memo capacity is bounded by ring phases times depth.
        charge = 4 * (level + 1) + len(word) * (level + 1)
        self.scratch.acquire(charge, charge)
        try:
            local: dict[tuple[Ring, int, int], int] = {}
            pending = [root]

            def lookup(key: tuple[Ring, int, int]) -> int | None:
                value = self.inlets.get(key)
                return local.get(key) if value is None else value

            while pending:
                key = pending[-1]
                if lookup(key) is not None:
                    pending.pop()
                    continue
                motif, offset, depth = key
                if depth == 0:
                    result = motif[offset]
                else:
                    left = motif, offset, depth - 1
                    right = motif, (offset + (1 << (depth - 1))) % len(motif), depth - 1
                    a = lookup(left)
                    if a is None:
                        pending.append(left)
                        continue
                    b = lookup(right)
                    if b is None:
                        pending.append(right)
                        continue
                    result = self._pair(a, b)
                local[key] = result
                retained = 2 + len(motif)
                if self.scratch.try_acquire(1, retained):
                    self.inlets[key] = result
                    self.retained_nodes += retained
                # Short tiles can have several valid periodic extensions.
                # Retain just one sound proof; ambiguity cannot create a
                # false cone hit because every dependency is inside the tile.
                if self.enabled and (1 << depth) >= len(motif):
                    self._tag(result, motif, offset)
                pending.pop()
            root_result = lookup(root)
            if root_result is None:
                raise AssertionError("missing periodic tile")
            return root_result
        finally:
            self.scratch.release(charge, charge)

    def middle(
        self,
        root: int,
        level: int,
    ) -> int | None:
        if not self.enabled or level < 3:
            return None
        tag = self.tags.get(root)
        if tag is None:
            return None
        word, phase = tag
        span = 1 << (level - 1)
        if span < len(word):
            return None
        target, offset = self.power.power(word, phase + span, level - 1)
        result = self.tile(target, offset, level - 1)
        self.shortcuts += 1
        return result

    def close(self) -> None:
        count = len(self.tags) + len(self.inlets)
        self.tags.clear()
        self.inlets.clear()
        self.scratch.release(count, self.retained_nodes)
        self.retained_nodes = 0
        self.enabled = False
        self.power.close()
