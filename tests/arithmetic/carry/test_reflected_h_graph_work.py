"""Incremental work callbacks for H grammar and temporal scratch."""

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.temporal_cone_scratch import (
    TemporalSquareScratchReservation,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger


def test_arena_work_refuses_before_interning_and_preserves_old_rows() -> None:
    ledger = ResourceLedger()
    remaining = 1

    def charge() -> None:
        nonlocal remaining
        if not remaining:
            raise BlockContextBudgetExceeded("H graph work exhausted")
        remaining -= 1

    arena = LedgerSLPArena(ledger, "h-work-test", "workspace", on_work=charge)
    try:
        node = arena.terminal(23)
        count = len(arena.nodes)
        with pytest.raises(BlockContextBudgetExceeded, match="work exhausted"):
            arena.terminal(24)
        assert len(arena.nodes) == count
        assert arena.materialize(node) == (23,)
    finally:
        arena.dispose()
    assert ledger.entries == ledger.nodes == 0


def test_scratch_work_charges_reused_capacity_and_refuses_before_acquire() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("h-scratch-work-test", "workspace")
    remaining = 4

    def charge(amount: int) -> None:
        nonlocal remaining
        if amount > remaining:
            raise BlockContextBudgetExceeded("H graph work exhausted")
        remaining -= amount

    try:
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner), on_work=charge
        ) as scratch:
            scratch.acquire(2, 2)
            scratch.release(2, 2)
            scratch.acquire(2, 2)
            with pytest.raises(BlockContextBudgetExceeded, match="work exhausted"):
                scratch.acquire(1, 1)
            scratch.release(2, 2)
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
    assert ledger.entries == ledger.nodes == 0
