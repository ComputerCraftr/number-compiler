"""Ordered doubling of one constant source-bound decimal grammar."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.carry.constant_run import constant_run

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.arithmetic.automata.slp import BimachineSLPProjector


def constant_source_product(
    arena: LedgerSLPArena,
    projector: BimachineSLPProjector,
    root: int,
    scratch_owner: int,
) -> tuple[int, int] | None:
    """Issue an MSD-first product from a homogeneous SLP, preserving its carry."""
    node = arena.nodes[root]
    width = node.length
    while node.kind == "REPEAT" or (node.kind == "CONCAT" and node.left == node.right):
        child = node.child if node.kind == "REPEAT" else node.left
        following = arena.nodes[child]
        if following.length >= node.length:
            raise ValueError("invalid constant-run source grammar")
        node = following
    if (
        node.kind != "TERM"
        or not 1 <= node.symbol <= 9
        or projector.cached_application(root) is not None
    ):
        return None
    with arena.ledger.reservation(scratch_owner, entries=16, nodes=32):
        run = constant_run(10, 2, node.symbol, 0, width)
        high = arena.terminal(run.carry) if run.carry else arena.empty()
        interior = arena.repeat(arena.terminal(run.digit), run.repetitions)
        low = arena.word(run.prefix[::-1])
        return arena.concat(arena.concat(high, interior), low), run.evaluations
