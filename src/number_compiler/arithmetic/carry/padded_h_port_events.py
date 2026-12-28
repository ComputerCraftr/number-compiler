"""Ordered interior carry events for one padded reflected H transition.

This local receiver does not issue a source, validate a halo, or authorize a
cyclic return. A caller must use its own live source-bound padded-H admission.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.resources.ledger import ResourceLedger


@dataclass(frozen=True, slots=True)
class PaddedHPortEvent:
    """One digit's first/second carry and their corresponding remainders."""

    c1: int
    c2: int
    r1: int
    r2: int

    def token(self) -> int:
        """Pack the four bounded values without dropping ×5 carry planes."""
        if any(
            type(value) is not int or not 0 <= value < 5
            for value in (self.c1, self.c2, self.r1, self.r2)
        ):
            raise ValueError("padded H event channel is outside 0..4")
        return ((self.c1 * 5 + self.c2) * 5 + self.r1) * 5 + self.r2

    @classmethod
    def from_token(cls, token: int) -> PaddedHPortEvent:
        """Recover all four channels from a stored nonnegative event token."""
        if type(token) is not int or not 0 <= token < 5**4:
            raise ValueError("invalid padded H event token")
        remaining, r2 = divmod(token, 5)
        remaining, r1 = divmod(remaining, 5)
        c1, c2 = divmod(remaining, 5)
        return cls(c1, c2, r1, r2)


def h_stages(previous: int, current: int, multiplier: int) -> tuple[int, int, int]:
    """Shared first pass for the H endpoint and its ordered carry ports."""
    divisor = 10 // multiplier
    low_previous, high_previous = previous % 10, previous // 10
    low, high = current % 10, current // 10
    before = multiplier * (high_previous % divisor) + low_previous // divisor
    first = multiplier * (low % divisor) + high_previous // divisor
    second = multiplier * (high % divisor) + low // divisor
    return before, first, second


def padded_h_pair_ports(
    previous: int, current: int, multiplier: int
) -> tuple[PaddedHPortEvent, PaddedHPortEvent]:
    """Emit the two output-digit events for one exact adjacent cell pair."""
    if type(multiplier) is not int or multiplier not in (2, 5):
        raise ValueError("padded H port multiplier must be 2 or 5")
    if type(previous) is not int or not 0 <= previous < 100:
        raise ValueError("invalid previous padded H cell")
    if type(current) is not int or not 0 <= current < 100:
        raise ValueError("invalid current padded H cell")
    divisor = 10 // multiplier
    high_previous, low = previous // 10, current % 10
    before, first, second = h_stages(previous, current, multiplier)
    return (
        PaddedHPortEvent(
            high_previous // divisor,
            first // divisor,
            high_previous % divisor,
            before % divisor,
        ),
        PaddedHPortEvent(
            low // divisor, second // divisor, low % divisor, first % divisor
        ),
    )


def padded_h_port_emitter(
    output: LedgerSLPArena, multiplier: int
) -> Callable[[int, int], int]:
    """Make an adjacent-pair emitter for an already owned output arena.

    The caller owns and retires the ledgered arena. Feed the returned callback
    to the existing adjacent-cell SLP fold; the fold preserves finite source
    order and keeps repeats compressed. It deliberately omits exterior ports.
    """
    if type(output) is not LedgerSLPArena:
        raise TypeError("padded H port emitter requires a ledgered arena")
    if type(multiplier) is not int or multiplier not in (2, 5):
        raise ValueError("padded H port multiplier must be 2 or 5")

    def emit(previous: int, current: int) -> int:
        first, second = padded_h_pair_ports(previous, current, multiplier)
        return output.word((first.token(), second.token()))

    return emit


@dataclass(slots=True)
class PaddedHFirstPortDemand:
    """One issued H-step port stream, including both finite zero seams.

    The caller dedicates a fresh `output` exclusively to this demand and must
    retire it. The root is an observation, not authorization for another action.
    """

    output: LedgerSLPArena
    root: int | None = field(default=None, init=False)

    def preflight(self, ledger: ResourceLedger, scratch_owner: int) -> None:
        """Reject a stale, foreign, reused or non-dedicated arena before work."""
        if self.root is not None:
            raise ValueError("padded H port demand was already fulfilled")
        if (
            type(ledger) is not ResourceLedger
            or type(self.output) is not LedgerSLPArena
        ):
            raise TypeError("padded H port demand requires a ledgered output")
        if self.output.ledger is not ledger:
            raise ValueError("padded H port output belongs to another ledger")
        self.output.empty()
        if len(self.output.nodes) != 1 or self.output.node_id_generation != 0:
            raise ValueError("padded H port output must be a fresh dedicated arena")
        ledger.reserve(scratch_owner, entries=0, nodes=0)

    def rollback(self) -> None:
        """Withdraw this demand if the source owner fails during retirement."""
        if self.root is not None:
            self.output.rollback_unpublished_suffix(1)
            self.root = None

    def capture(
        self,
        source: LedgerSLPArena,
        source_root: int,
        multiplier: int,
        ledger: ResourceLedger,
        scratch_owner: int,
    ) -> None:
        """Fold a finite inlet; this diagnostic call does not issue authority."""
        from number_compiler.arithmetic.carry.reflected_h_slp_summary import (
            adjacent_cell_summary,
        )

        self.preflight(ledger, scratch_owner)
        if (
            type(source) is not LedgerSLPArena
            or source is self.output
            or source.ledger is not ledger
        ):
            raise ValueError("padded H port demand requires one live source ledger")
        if type(source_root) is not int or not 0 <= source_root < len(source.nodes):
            raise ValueError("invalid padded H source root")
        source.empty()
        self.output.empty()
        if not source.nodes[source_root].length:
            raise ValueError("padded H source must not be empty")
        checkpoint = len(self.output.nodes)
        try:
            emit = padded_h_port_emitter(self.output, multiplier)
            summary = adjacent_cell_summary(
                source, source_root, emit, self.output, ledger, scratch_owner
            )
            if summary.first is None or summary.last is None:
                raise ValueError("padded H source omitted its finite seams")
            left = emit(0, summary.first)
            right = emit(summary.last, 0)
            root = self.output.concat_many((left, summary.internal, right))
        except BaseException:
            self.output.rollback_unpublished_suffix(checkpoint)
            raise
        self.root = root


class PaddedHFinalPortDemand(PaddedHFirstPortDemand):
    """Ordered ports on the aligned physical predecessor of the final H step.

    The issuer validates the retained predecessor's crop and alignment before
    capture. The root remains an observation and grants no further transition.
    """

    __slots__ = ()


class UnalignedHPredecessor(ValueError):
    """The retained raw predecessor has no admitted physical alignment."""


def checked_h_predecessor(
    arena: LedgerSLPArena, root: int, ledger: ResourceLedger, owner: int
) -> int:
    """Keep an aligned physical predecessor, trimming only its zero suffix."""
    from number_compiler.arithmetic.automata.slp_walks import symbol_at
    from number_compiler.arithmetic.carry.reflected_h_slp_summary import (
        cell_slp_interval,
        slp_zero_edges,
    )

    first_zeroes, trailing_zeroes = slp_zero_edges(arena, root, ledger, owner)
    if first_zeroes or symbol_at(arena, root, 0) % 10 == 0:
        raise UnalignedHPredecessor("final H predecessor is not physically aligned")
    if trailing_zeroes:
        return cell_slp_interval(
            arena, root, 0, arena.nodes[root].length - trailing_zeroes
        )
    return root
