"""Source-bound radix-19 coefficient carry cochain for decimal reverse/add.

Symmetric decimal pair sums form a redundant coefficient alphabet 0..18;
they are not digits of a radix-19 reversal.  This module folds their exact
decimal carry correction over the issued source SLP, including CONCAT and
REPEAT, without materializing a successor or expanding a repeated word.

The resulting polynomial is an exact one-step spatial projection. It does
not authorize an unknown temporal growth word or a complete future integer.

The cochain node-visit metric counts evaluated algebra units consistently:
one per emitted encoded symbol in the bounded finite path, or one per unique
reachable SLP node in the compressed DAG path. It does not count worklist pops.
"""

from __future__ import annotations

from collections.abc import Callable
from contextlib import closing
from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.arithmetic.fields.decimal_pair_partition import (
    DECIMAL_PAIR_BAND_NAMES,
    DecimalPairBand,
    decimal_pair_band,
)
from number_compiler.arithmetic.fields.morphism_core import binary_power
from number_compiler.resources.metric_keys import reverse_add as _reverse_add_keys
from number_compiler.resources.owned_memo import LedgerReservation
from number_compiler.sequences.reverse_add.carry_boundary.q19_word_summary import (
    FoldedPairAction,
)

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
        ReversePairOutputOccurrence,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )


@dataclass(frozen=True, slots=True)
class Radix19CarryBlock:
    """Polynomial and two-ingress carry summaries for one coefficient block."""

    length: int
    shift: int
    pairs: int
    carry: tuple[int, int]
    reverse_carry: tuple[int, int]
    reverse_tail: tuple[int, int]
    exits: tuple[int, int]
    z: int
    modulus: int

    @classmethod
    def identity(cls, z: int, modulus: int) -> Radix19CarryBlock:
        if type(z) is not int or type(modulus) is not int or modulus < 2:
            raise ValueError("cochain ring requires integer z and modulus >= 2")
        return cls(
            0, 1 % modulus, 0, (0, 0), (0, 0), (0, 0), (0, 1), z % modulus, modulus
        )

    @classmethod
    def atom(cls, symbol: int, z: int, modulus: int) -> Radix19CarryBlock:
        if type(symbol) is not int or not 0 <= symbol <= 18:
            raise ValueError("radix-19 pair coefficient must be in 0..18")
        if type(z) is not int or type(modulus) is not int or modulus < 2:
            raise ValueError("cochain ring requires integer z and modulus >= 2")
        exits = (int(symbol >= 10), int(symbol >= 9))
        return cls(
            1,
            z % modulus,
            symbol % modulus,
            exits,
            exits,
            (0, 0),
            exits,
            z % modulus,
            modulus,
        )

    def then(
        self,
        upper: Radix19CarryBlock,
        *,
        on_compose: Callable[[], None] | None = None,
    ) -> Radix19CarryBlock:
        """Append the more significant coefficients with correlated ingress."""
        if type(upper) is not Radix19CarryBlock or (self.z, self.modulus) != (
            upper.z,
            upper.modulus,
        ):
            raise ValueError("carry blocks require the same polynomial ring")
        if not self.length:
            return upper
        if not upper.length:
            return self
        if on_compose is not None:
            on_compose()
        m, z = self.modulus, self.z
        upper_ingress = self.exits
        exits: tuple[int, int] = (
            upper.exits[upper_ingress[0]],
            upper.exits[upper_ingress[1]],
        )
        carry: tuple[int, int] = (
            (self.carry[0] + self.shift * upper.carry[upper_ingress[0]]) % m,
            (self.carry[1] + self.shift * upper.carry[upper_ingress[1]]) % m,
        )
        reverse_carry: tuple[int, int] = (
            (
                upper.shift * self.reverse_carry[0]
                + upper.reverse_carry[upper_ingress[0]]
            )
            % m,
            (
                upper.shift * self.reverse_carry[1]
                + upper.reverse_carry[upper_ingress[1]]
            )
            % m,
        )
        # Drop the terminal carry coefficient without dividing by z.
        reverse_tail: tuple[int, int] = (
            (
                upper.reverse_tail[upper_ingress[0]]
                + pow(z, upper.length - 1, m) * self.reverse_carry[0]
            )
            % m,
            (
                upper.reverse_tail[upper_ingress[1]]
                + pow(z, upper.length - 1, m) * self.reverse_carry[1]
            )
            % m,
        )
        return Radix19CarryBlock(
            self.length + upper.length,
            self.shift * upper.shift % m,
            (self.pairs + self.shift * upper.pairs) % m,
            carry,
            reverse_carry,
            reverse_tail,
            exits,
            z,
            m,
        )

    def repeat(
        self, count: int, *, on_compose: Callable[[], None] | None = None
    ) -> Radix19CarryBlock:
        if type(count) is not int or count < 0:
            raise ValueError("cochain repetition count must be nonnegative")
        return binary_power(
            self,
            count,
            identity=self.identity(self.z, self.modulus),
            compose=lambda first, second: first.then(second, on_compose=on_compose),
        ).value

    def normalized_polynomial(self, ingress: int = 0) -> int:
        """Evaluate normalized decimal digits, including a terminal carry."""
        if type(ingress) is not int or ingress not in (0, 1):
            raise ValueError("incoming carry must be Boolean")
        return (
            self.pairs + ingress + (self.z - 10) * self.carry[ingress]
        ) % self.modulus

    def successor_pair_polynomial(self) -> int:
        """Evaluate every next symmetric pair from the physical zero ingress."""
        if self.length == 0:
            raise ValueError("empty pair tape has no decimal successor")
        growth = self.exits[0]
        reflected = (
            self.reverse_tail[0] - 10 * self.reverse_carry[0]
            if growth == 0
            else self.reverse_carry[0] - 10 * self.z * self.reverse_carry[0]
        )
        return (
            (1 + (self.z if growth else 1)) * self.pairs
            + (self.z - 10) * self.carry[0]
            + reflected
        ) % self.modulus


# Streaming is bounded by expanded half length; REPEAT grammars stay compressed.
_FINITE_HALF_LIMIT = 32


def _verified_source_result(
    result: Radix19CarryBlock, source: ReversePairOutputOccurrence
) -> Radix19CarryBlock:
    if result.length != source.pair_width:
        raise AssertionError("carry cochain lost palindrome or center")
    if result.exits[0] != source.output_width - source.pair_width:
        raise AssertionError("cochain growth disagrees with issued source")
    return result


def _fold_finite_half(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    z: int,
    modulus: int,
) -> Radix19CarryBlock:
    """Compose both half orientations in one bounded, charged source stream."""
    zero = Radix19CarryBlock.identity(z, modulus)
    forward = reverse = previous_reverse = zero
    count = 0
    expected = owner.arena.nodes[source.root].length
    parity: int | None = None

    def composed() -> None:
        owner.ledger.bump(_reverse_add_keys.REVERSE_RADIX19_COCHAIN_COMPOSITIONS)

    # Six simultaneous two-ingress blocks, including composition temporaries.
    with owner.ledger.reservation(owner.scratch_owner, nodes=96):
        with closing(owner.iter_encoded_symbols(source)) as symbols:
            for index, symbol in enumerate(symbols):
                count += 1
                owner.ledger.bump(_reverse_add_keys.REVERSE_RADIX19_COCHAIN_NODE_VISITS)
                if index == 0:
                    parity = symbol - 19
                    if parity not in (0, 1):
                        raise ValueError("invalid Q19 parity tag")
                elif index == expected - 1:
                    if symbol != 21:
                        raise ValueError("invalid Q19 end-of-word symbol")
                else:
                    atom = Radix19CarryBlock.atom(symbol, z, modulus)
                    previous_reverse = reverse
                    reverse = atom.then(reverse, on_compose=composed)
                    forward = forward.then(atom, on_compose=composed)
        if count != expected or parity is None:
            raise AssertionError("issued Q19 half changed during traversal")
        result = forward.then(
            previous_reverse if parity else reverse, on_compose=composed
        )
        return _verified_source_result(result, source)


def fold_source_pair_cochain(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    *,
    z: int,
    modulus: int,
) -> Radix19CarryBlock:
    """Fold the authenticated physical palindrome and its center once."""
    owner.validate_issued_occurrence(source)
    if owner.base != 10:
        raise ValueError("Q19 decimal carry projection requires base 10")
    if type(z) is not int or type(modulus) is not int or modulus < 2:
        raise ValueError("integer evaluation and modulus >= 2 required")
    if owner.arena.nodes[source.root].length - 2 <= _FINITE_HALF_LIMIT:
        return _fold_finite_half(owner, source, z, modulus)
    zero = Radix19CarryBlock.identity(z, modulus)
    identity = FoldedPairAction(zero, zero, zero)

    def record_composition() -> None:
        owner.ledger.bump(_reverse_add_keys.REVERSE_RADIX19_COCHAIN_COMPOSITIONS)

    def terminal(symbol: int) -> FoldedPairAction[Radix19CarryBlock]:
        if symbol in (19, 20, 21):
            return identity
        atom = Radix19CarryBlock.atom(symbol, z, modulus)
        return FoldedPairAction(atom, atom, zero)

    def concatenate(
        left: FoldedPairAction[Radix19CarryBlock],
        right: FoldedPairAction[Radix19CarryBlock],
    ) -> FoldedPairAction[Radix19CarryBlock]:
        prefix_reverse = (
            right.prefix_reverse.then(left.reverse, on_compose=record_composition)
            if right.forward.length
            else left.prefix_reverse
        )
        return FoldedPairAction(
            left.forward.then(right.forward, on_compose=record_composition),
            right.reverse.then(left.reverse, on_compose=record_composition),
            prefix_reverse,
        )

    def repeat(
        value: FoldedPairAction[Radix19CarryBlock], count: int
    ) -> FoldedPairAction[Radix19CarryBlock]:
        if count == 0 or value.forward.length == 0:
            return identity
        return FoldedPairAction(
            value.forward.repeat(count, on_compose=record_composition),
            value.reverse.repeat(count, on_compose=record_composition),
            value.prefix_reverse.then(
                value.reverse.repeat(count - 1, on_compose=record_composition),
                on_compose=record_composition,
            ),
        )

    # Keep one exact evaluation per shared node. Reference counts drop each
    # summary after its final parent consumes it; a tiny LRU would instead
    # re-expand shared diamonds. Charge use rows, live tasks and each retained
    # summary before allocation, only for this root's reachable DAG.
    with LedgerReservation(owner.ledger, owner.scratch_owner) as reservation:
        reservation.reserve(nodes=192)

        def schedule(count: int) -> None:
            reservation.reserve(entries=count, nodes=2 * count)
            owner.ledger.bump(
                _reverse_add_keys.REVERSE_RADIX19_COCHAIN_WORK_ITEMS, count
            )

        def unschedule(count: int) -> None:
            reservation.release(entries=count, nodes=2 * count)

        def reference_entry(_node: int) -> None:
            reservation.reserve(entries=1, nodes=2)
            owner.ledger.bump(
                _reverse_add_keys.REVERSE_RADIX19_COCHAIN_DEPENDENCY_NODES
            )

        def reference_release(_node: int) -> None:
            reservation.release(entries=1, nodes=2)

        def evaluate(_node: int) -> None:
            reservation.reserve(entries=1, nodes=48)
            owner.ledger.bump(_reverse_add_keys.REVERSE_RADIX19_COCHAIN_NODE_VISITS)

        def release_value(_node: int) -> None:
            reservation.release(entries=1, nodes=48)

        summaries = fold_slp_dag(
            owner.arena,
            source.root,
            empty_value=identity,
            terminal_value=terminal,
            concatenate=concatenate,
            repeat=repeat,
            on_schedule=schedule,
            on_evaluate=evaluate,
            on_unschedule=unschedule,
            reclaim_values=True,
            on_reference_entry=reference_entry,
            on_reference_release=reference_release,
            on_value_release=release_value,
        )
        try:
            result = summaries[source.root].physical(
                owner.root_width_parity(source.root), record_composition
            )
            return _verified_source_result(result, source)
        finally:
            summaries.clear()


def source_walsh64_mod5(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    *,
    channel: str,
    start: int = 0,
) -> tuple[int, ...]:
    """Transform 64 authenticated source or conditional future Boolean lanes."""
    from number_compiler.arithmetic.fields.walsh import walsh64_mod5
    from number_compiler.sequences.reverse_add.carry_boundary.q19_conditional_stencil import (
        GuardedPairStencil,
    )

    owner.validate_issued_occurrence(source)
    if type(start) is not int or start < 0:
        raise ValueError("Walsh lane start must be nonnegative")
    allowed = {
        *DECIMAL_PAIR_BAND_NAMES,
        "carry",
        "reflected_xor",
        "future_eq",
        "future_gt_high",
    }
    if channel not in allowed:
        raise ValueError("Walsh channel must name a certified Boolean pair port")
    stencil = GuardedPairStencil.from_occurrence(owner, source)
    width = (
        stencil.target_pair_width
        if channel.startswith("future_")
        else source.pair_width
    )
    if start + 64 > width:
        raise ValueError("Walsh64 exceeds the certified pair width")
    mask = 0
    for lane in range(64):
        index = start + lane
        if channel.startswith("future_"):
            symbol = stencil.cell_at(owner, index).coefficient
            expected = (
                DecimalPairBand.EQ
                if channel == "future_eq"
                else DecimalPairBand.GT_HIGH
            )
            bit = decimal_pair_band(symbol) is expected
        elif channel == "carry":
            bit = bool(stencil.carry_at(owner, index + 1))
        elif channel == "reflected_xor":
            bit = bool(
                stencil.carry_at(owner, index)
                ^ stencil.carry_at(owner, source.pair_width - 1 - index)
            )
        else:
            pair = owner.pair_value_at(source, index)
            bit = decimal_pair_band(pair) is DecimalPairBand(channel)
        mask |= int(bit) << lane
    return walsh64_mod5(mask)


__all__ = ["Radix19CarryBlock", "fold_source_pair_cochain", "source_walsh64_mod5"]
