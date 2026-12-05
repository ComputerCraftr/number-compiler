"""Source-bound quiet return and delayed-inlet controls."""

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.carry_boundary import (
    q19_one_birth_ingress as ingress,
)
from number_compiler.sequences.reverse_add.carry_boundary.border_carry_safety import (
    BorderTile,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)


def test_retained_quiet_window_contracts_the_receiving_two_cell_frontier(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    value = 9111111111111118
    results: list[BorderTile | None] = []
    edge_counts: list[int] = []
    source_counts: list[int] = []
    for retained in (False, True):
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(
            ledger, tuple(map(int, str(value)[::-1])), base=10
        )
        try:
            if retained:
                prior = owner.certify_border_growth(
                    owner.initial, steps=2, window_digits=6
                )
                prior.validate(owner, owner.initial)
                assert not ingress.retained_quiet_return(
                    owner, owner.initial, max_states=1
                )
                original = prior.window_tiles
                object.__setattr__(prior, "window_tiles", ())
                with pytest.raises(ValueError, match="altered"):
                    ingress.retained_quiet_return(owner, owner.initial, max_states=100)
                object.__setattr__(prior, "window_tiles", original)
            before = ledger.counters.get(
                "reverse_q19_border_control_edge_transitions", 0
            )
            source_key = "reverse_q19_border_control_source_pair_inspections"
            before_source = ledger.counters.get(source_key, 0)
            before_receipts = len(owner.issuance_registry.border_certificates)
            current = owner.certify_border_growth(
                owner.initial, steps=4, window_digits=2
            )
            current.validate(owner, owner.initial)
            edge_counts.append(
                ledger.counters.get("reverse_q19_border_control_edge_transitions", 0)
                - before
            )
            source_counts.append(ledger.counters.get(source_key, 0) - before_source)
            assert (
                len(owner.issuance_registry.border_certificates) == before_receipts + 1
            )
            results.append(current.window_tiles[-1])
            assert current.growth_word == (1, 0, 1, 0)
        finally:
            owner.dispose()
        assert ledger.nodes == ledger.entries == 0
    for _ in range(4):
        value += int(str(value)[::-1])
    assert results == [
        None,
        BorderTile(2, int(str(value)[:2]), int(str(value)[-2:])),
    ]
    assert edge_counts[1] < edge_counts[0]
    assert source_counts[1] == source_counts[0]


def test_quiet_return_receipt_rejects_a_foreign_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    ledger = ResourceLedger()
    first = ReversePairQ19OutputOwner(
        ledger, tuple(map(int, "9111111111111118"[::-1])), base=10
    )
    other = ReversePairQ19OutputOwner(
        ledger, tuple(map(int, "9111111111111119"[::-1])), base=10
    )
    try:
        first.certify_border_growth(first.initial, steps=2, window_digits=6)
        with pytest.raises((ValueError, TypeError)):
            ingress.retained_quiet_return(first, other.initial, max_states=100)
    finally:
        other.dispose()
        first.dispose()
    assert ledger.nodes == ledger.entries == 0
