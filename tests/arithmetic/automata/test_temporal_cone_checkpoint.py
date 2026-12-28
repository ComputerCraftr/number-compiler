"""Transactional final-inlet checkpoints use one ordered temporal bank."""

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.temporal_cone_checkpoint import (
    advance_h_with_predecessor,
)
from number_compiler.resources.ledger import ResourceLedger


def test_checkpoint_orders_subspans_and_retains_last_inlet() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "checkpoint", "arithmetic")
    try:
        source = arena.terminal(1)
        calls: list[int] = []

        def advance(current: LedgerSLPArena, root: int, span: int) -> int:
            calls.append(span)
            return current.concat(root, current.terminal(span))

        endpoint, predecessor = advance_h_with_predecessor(
            arena, source, 4, advance, lambda: pytest.fail("unexpected discard")
        )
        assert calls == [2, 1, 1]
        assert arena.materialize(predecessor) == (1, 2, 1)
        assert arena.materialize(endpoint) == (1, 2, 1, 1)
        with pytest.raises(ValueError, match="dyadic"):
            advance_h_with_predecessor(arena, source, 3, advance, lambda: None)
        assert calls == [2, 1, 1]
    finally:
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_checkpoint_rolls_back_intermediate_roots_on_failure() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "checkpoint-failure", "arithmetic")
    try:
        source = arena.terminal(1)
        checkpoint = len(arena.nodes)
        discarded: list[bool] = []

        def advance(current: LedgerSLPArena, root: int, span: int) -> int:
            if span == 1:
                raise RuntimeError("injected failure")
            return current.concat(root, current.terminal(span))

        with pytest.raises(RuntimeError, match="injected"):
            advance_h_with_predecessor(
                arena, source, 4, advance, lambda: discarded.append(True)
            )
        assert len(arena.nodes) == checkpoint
        assert discarded == [True]
        assert arena.materialize(source) == (1,)
    finally:
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0
