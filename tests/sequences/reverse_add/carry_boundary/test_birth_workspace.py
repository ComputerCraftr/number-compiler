"""A first-birth fold owns only its independently reserved peaks."""

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.sequences.reverse_add.carry_boundary.q19_birth_action import (
    read_initial_birth,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)


def test_grammar_peaks_and_exclusive_unwind(monkeypatch: pytest.MonkeyPatch) -> None:
    pairs = [17, 9] + [9] * 10_000 + [0, 5, 5]
    digits = tuple(min(9, p) for p in pairs) + tuple(
        max(0, p - 9) for p in reversed(pairs)
    )
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    reserve = LedgerReservation.reserve
    writes: list[tuple[int, int]] = []

    def count(self: LedgerReservation, *, nodes: int = 0, entries: int = 0) -> None:
        reserve(self, nodes=nodes, entries=entries)
        writes.append((nodes, entries))

    try:
        with LedgerReservation(ledger, owner.scratch_owner) as sibling:
            sibling.reserve(nodes=2000, entries=200)
            base = ledger.nodes, ledger.entries
            monkeypatch.setattr(LedgerReservation, "reserve", count)
            result = read_initial_birth(owner, owner.initial, 9, 10020)
            assert (result.carry, result.inspected) == (1, 10001)
            assert len(writes) < 100 and all(n or e for n, e in writes)
            assert (ledger.nodes, ledger.entries) == base
            nodes = base[0] + sum(n for n, _ in writes)
            entries = base[1] + sum(e for _, e in writes)
            assert entries == base[1] + 64 + result.nodes
            for ledger.max_nodes, ledger.max_cache_entries in (
                (nodes - 1, entries),
                (nodes, entries - 1),
            ):
                with pytest.raises(BlockContextBudgetExceeded):
                    read_initial_birth(owner, owner.initial, 9, 10020)
                assert (ledger.nodes, ledger.entries) == base
            ledger.max_nodes, ledger.max_cache_entries = nodes, entries
            assert read_initial_birth(owner, owner.initial, 9, 10020) == result
            assert (ledger.nodes, ledger.entries) == base
    finally:
        owner.dispose()
    assert ledger.nodes == ledger.entries == 0
