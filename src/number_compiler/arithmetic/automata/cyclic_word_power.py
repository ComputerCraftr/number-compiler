"""Exact rotation-covariant periodic word actions, not occurrence frontiers.

For R_a(w)[i] = w[(i+a) mod len(w)], an admitted translation-invariant
step S obeys S R_a = R_a S. A dyadic action on a canonical primitive word
returns (canonical target, phase shift). Composition adds the shifts modulo
the target period, which divides the source period. The caller authenticates
the periodic region and the locality of S; this module grants no halo proof.
"""

from __future__ import annotations

from collections.abc import Callable

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded

from .word_period import primitive_rotation

Ring = tuple[int, ...]
RingAction = tuple[Ring, int]
RingKey = tuple[Ring, int]


def canonical_ring(word: Ring, phase: int = 0) -> RingAction:
    if not word:
        raise ValueError("periodic ring is empty")
    period, offset, _ = primitive_rotation(word)
    primitive = word[:period]
    return primitive[offset:] + primitive[:offset], (phase - offset) % period


def rotate_ring(word: Ring, phase: int) -> Ring:
    phase %= len(word)
    return word[phase:] + word[:phase]


class CyclicWordPower:
    """Owner-local dyadic ring responses keyed before evaluating descendants.

    Only canonical motif and dyadic action depth enter the memo. Physical
    source coordinates, rotations, and repeat counts never enter it. Work is
    proportional to distinct ring/depth keys, not asserted O(log t) in general.
    The optional reserve/release callbacks account for retained action words.
    """

    def __init__(
        self,
        step: Callable[[Ring], Ring],
        reserve: Callable[[int, int], None] | None = None,
        release: Callable[[int, int], None] | None = None,
        batch: Callable[[bytes, int], tuple[bytes, int, int]] | None = None,
        edges: Callable[[bytes, bytes, int], tuple[bytes, bytes]] | None = None,
        splice: Callable[..., object] | None = None,
    ) -> None:
        if (reserve is None) != (release is None):
            raise ValueError("incomplete cyclic action resource handles")
        self._step = step
        self._batch = batch
        self.edges = edges
        self.splice = splice
        self.splice_hits = 0
        self.splice_compositions = 0
        self.splice_edge_cells = 0
        self.splice_source_cells = 0
        self.splice_stack_array_bytes = 0
        self.splice_witness_comparisons = 0
        self.native_batch_hits = 0
        self.native_steps = 0
        self.native_skipped = 0
        self._reserve = reserve
        self._release = release
        self._memo: dict[RingKey, RingAction] = {}
        self._nodes = 0
        self.hits = 0
        self.misses = 0
        self.local_cells = 0
        self.closed_rotations = 0

    def _store(self, key: RingKey, result: RingAction) -> None:
        nodes = 2 + len(key[0]) + len(result[0])
        if self._reserve is not None:
            self._reserve(1, nodes)
        self._memo[key] = result
        self._nodes += nodes
        self.misses += 1

    def _one(self, motif: Ring) -> RingAction:
        key = motif, 0
        result = self._memo.get(key)
        if result is None:
            charge = 4 * len(motif)
            if self._reserve is not None:
                self._reserve(charge, charge)
            try:
                raw = self._step(motif)
                self.local_cells += len(motif)
                if len(raw) != len(motif):
                    raise ValueError("cyclic step must preserve ring extent")
                result = canonical_ring(raw)
                self._store(key, result)
            finally:
                if self._release is not None:
                    self._release(charge, charge)
        return result

    def is_rotor(self, word: Ring) -> bool:
        """Exact one-action return to the canonical motif, not a sampled orbit."""
        motif, _ = canonical_ring(word)
        return self._one(motif)[0] == motif

    def source_rotation(self, word: Ring) -> int | None:
        """Verify one nonidentity rotation of the caller's exact motif."""
        output = self._step(word)
        self.local_cells += len(word)
        if len(output) != len(word):
            raise ValueError("cyclic step must preserve ring extent")
        distinct = False
        for index, value in enumerate(output):
            self.splice_witness_comparisons += 1
            if value != word[index]:
                distinct = True
        if not distinct:
            return None
        for shift in range(1, len(word)):
            match = True
            for index, value in enumerate(output):
                self.splice_witness_comparisons += 1
                if value != word[(index + shift) % len(word)]:
                    match = False
                    break
            if match:
                return shift
        return None

    def _closed_orbit_power(self, motif: Ring, depth: int) -> RingAction | None:
        """Solve a finite canonical motif graph and its rotation cocycle.

        The budget bounds distinct semantic motifs, never time or represented
        cells. No elapsed-time keys are retained. A nonclosing graph leaves
        the ordinary exact dyadic action available.
        """
        limit = 64
        charge = limit * 5
        if self._reserve is not None:
            self._reserve(charge, charge)
        try:
            # Only canonical words are graph vertices. A local cumulative
            # phase is an element of the original finite rotation group.
            positions: dict[Ring, int] = {}
            path: list[Ring] = []
            phases = [0]
            current = motif
            mod = len(motif)
            while current not in positions:
                if len(path) == limit:
                    return None
                positions[current] = len(path)
                path.append(current)
                current, shift = self._one(current)
                phases.append((phases[-1] + shift) % mod)
            start = positions[current]
            cycle = len(path) - start
            # Avoid forming the huge exponent 2**depth. The transient is
            # bounded by the finite semantic graph and can be crossed exactly.
            if depth < start.bit_length() and (1 << depth) < start:
                n = 1 << depth
                return path[n], phases[n] % len(path[n])
            period = cycle * mod
            rest = (pow(2, depth, period) - start) % period
            turns, tail = divmod(rest, cycle)
            target = path[start + tail]
            delta = (phases[-1] - phases[start]) % mod
            return target, (phases[start + tail] + turns * delta) % len(target)
        finally:
            if self._release is not None:
                self._release(charge, charge)

    def power(self, word: Ring, phase: int, depth: int) -> RingAction:
        """Return S**(2**depth)(R_phase(word)) as a pointed primitive ring."""
        if type(depth) is not int or depth < 0:
            raise ValueError("negative cyclic action depth")
        canonical, entry = canonical_ring(word, phase)
        root = canonical, depth
        memo = self._memo
        if root in memo:
            self.hits += 1
            target, shift = memo[root]
            return target, (entry + shift) % len(target)
        # A bounded direct batch executes only the requested action. It is a
        # periodic interior action, with its halo authenticated by the caller.
        if self._batch is not None and 1 <= depth <= 10 and len(canonical) <= 32:
            charge = 4 * len(canonical)
            if self._reserve is not None:
                self._reserve(charge, charge)
            try:
                result, executed, skipped = self._batch(bytes(canonical), 1 << depth)
                if executed < 1 or skipped < 0 or executed + skipped != 1 << depth:
                    raise ValueError("invalid native cyclic action accounting")
                if len(result) != len(canonical) or any(
                    value >= 100 for value in result
                ):
                    raise ValueError("invalid native cyclic action result")
                target, shift = canonical_ring(tuple(result))
                self._store(root, (target, shift))
                self.native_batch_hits += 1
                self.native_steps += executed
                self.native_skipped += skipped
                self.local_cells += len(canonical) * executed
                return target, (entry + shift) % len(target)
            finally:
                if self._release is not None:
                    self._release(charge, charge)
        first_target, first_shift = self._one(canonical)
        if not depth or first_target == canonical:
            # A single certified return to the rotation class gives a true
            # symbolic power. The requested depth is not a memo identity.
            if depth:
                self.closed_rotations += 1
            return first_target, (
                entry + first_shift * pow(2, depth, len(first_target))
            ) % len(first_target)
        if depth >= 7:
            try:
                closed = self._closed_orbit_power(canonical, depth)
            except BlockContextBudgetExceeded:
                closed = None
            if closed is not None:
                target, shift = closed
                return target, (entry + shift) % len(target)
        # One bounded postorder stack, with two possible lower-action keys
        # per parent. No loop over physical generations or represented cells.
        charge = 4 * (depth + 1)
        if self._reserve is not None:
            self._reserve(charge, charge)
        try:
            pending = [root]
            while pending:
                key = pending[-1]
                if key in memo:
                    self.hits += 1
                    pending.pop()
                    continue
                motif, level = key
                if level == 0:
                    self._one(motif)
                    pending.pop()
                    continue
                one = memo.get((motif, 0))
                if one is not None and one[0] == motif:
                    self._store(
                        key, (motif, one[1] * pow(2, level, len(motif)) % len(motif))
                    )
                    self.closed_rotations += 1
                    pending.pop()
                    continue
                lower = level - 1
                dependency = motif, lower
                first = memo.get(dependency)
                if first is not None:
                    middle, shift1 = first
                    dependency = middle, lower
                    second = memo.get(dependency)
                    if second is not None:
                        target, shift2 = second
                        self._store(key, (target, (shift1 + shift2) % len(target)))
                        pending.pop()
                        continue
                pending.append(dependency)
            target, shift = memo[root]
            return target, (entry + shift) % len(target)
        finally:
            if self._release is not None:
                self._release(charge, charge)

    def close(self) -> None:
        if self._release is not None and self._memo:
            self._release(len(self._memo), self._nodes)
        self._memo.clear()
        self._nodes = 0
