"""Source-bound quiet return and delayed-inlet controls."""

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add import q19_one_birth_ingress as ingress
from number_compiler.sequences.reverse_add.border_carry_safety import BorderTile
from number_compiler.sequences.reverse_add.q19_output import ReversePairQ19OutputOwner


def test_retained_quiet_window_contracts_the_receiving_two_cell_frontier(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    value = 9111111111111118
    results = []
    edge_counts = []
    source_counts = []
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


@pytest.mark.parametrize(("changed", "failure"), ((False, 140), (True, 131)))
def test_deep_quiet_inlet_first_failure_keeps_physical_correlation(
    changed: bool, failure: int
) -> None:
    pairs = [
        17,
        6,
        0,
        2,
        2,
        2,
        2,
        2,
        2,
        11,
        2,
        2,
        2,
        4,
        2,
        14,
        11,
        2,
        8,
        2,
        2,
        2,
        13,
        14,
        2,
        2,
        12,
        2,
        0,
        14,
        6,
        2,
        16,
    ]
    pairs.extend([2] * (220 - len(pairs)))
    if changed:
        pairs[44] = 5
    high = [min(pair, 9) for pair in pairs]
    low = [pair - digit for pair, digit in zip(pairs, high, strict=True)]
    value = int("".join(map(str, high + low[::-1])))
    for return_index in range(1, failure + 1):
        born = value + int(str(value)[::-1])
        successor = born + int(str(born)[::-1])
        # The inward failure is visible before the outer width word departs.
        if return_index == failure:
            assert int(str(born)[0]) + born % 10 == 8
            assert int(str(successor)[0]) + successor % 10 == 16
        else:
            assert int(str(successor)[0]) + successor % 10 == 17
        value = successor
