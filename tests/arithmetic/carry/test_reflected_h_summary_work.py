"""Incremental work hooks for exact H source normalization."""

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.carry.reflected_h_slp_summary import (
    cell_slp_interval,
    normalize_reflected_cell_slp,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger


def _normalized(limit: int | None) -> tuple[tuple[int, ...], int]:
    ledger = ResourceLedger()
    owner = ledger.register("h-meter-test", "workspace")
    arena = LedgerSLPArena(ledger, "h-meter-arena", "workspace")
    work = 0

    def charge() -> None:
        nonlocal work
        if limit is not None and work >= limit:
            raise BlockContextBudgetExceeded("H normalization work exhausted")
        work += 1

    try:
        source = arena.word((0, 0, 20, 31, 40, 0))
        result = normalize_reflected_cell_slp(
            arena, source, ledger, owner, on_work=charge
        )
        return arena.materialize(result), work
    finally:
        assert ledger.account_usage(owner) == (0, 0)
        arena.dispose()
        ledger.mark_disposed(owner)
        assert ledger.nodes == ledger.entries == 0


def test_h_normalization_charges_each_traversal_and_cleans_up_on_refusal() -> None:
    expected, work = _normalized(None)
    assert expected == (12, 3, 4)
    assert work > 0
    assert _normalized(work) == (expected, work)
    for limit in range(work):
        with pytest.raises(BlockContextBudgetExceeded, match="work exhausted"):
            _normalized(limit)


def test_h_interval_charges_before_reading_and_preserves_selection() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "h-meter-interval", "workspace")
    try:
        root = arena.repeat(arena.word((1, 2, 3)), 9)
        with pytest.raises(BlockContextBudgetExceeded):
            cell_slp_interval(
                arena,
                root,
                2,
                8,
                on_work=lambda: (_ for _ in ()).throw(BlockContextBudgetExceeded()),
            )
        result = cell_slp_interval(arena, root, 2, 8)
        assert arena.materialize(result) == (3, 1, 2, 3, 1, 2)
    finally:
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0
