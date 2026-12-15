"""Physical source and ledger controls for a growing xor2 Cartier action."""

import pytest

from number_compiler.api.query_types import Xor2Rev8TermQuery
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.xor_rev8.term import XorRev8Term
from tests.sequences.xor_rev8.literal import xor_oct_step


@pytest.mark.parametrize("seed", (4, 5, int("104", 8), int("1254", 8)))
def test_growing_source_band_matches_literal_physical_rows(seed: int) -> None:
    value = seed
    for index in range(48):
        query = Xor2Rev8TermQuery(
            seed=seed, index=index, max_state_bits=512, max_fallback_steps=0
        )
        term = XorRev8Term(query, None, None)
        assert term.read_digit_band(0, 16) == tuple(
            (value >> (3 * position)) & 7 for position in range(16)
        )
        if index:
            assert (
                term.resource_ledger.counters["xor_rev8_growing_cartier_admissions"]
                == 1
            )
        value = xor_oct_step(value, 2)


def test_growing_source_respects_scratch_refusal() -> None:
    query = Xor2Rev8TermQuery(
        seed=5, index=10**30, max_state_bits=128, max_fallback_steps=0
    )
    term = XorRev8Term(query, 100, 0)
    with pytest.raises(BlockContextBudgetExceeded):
        term.read_digit_band(0, 5)
    assert term.resource_ledger.nodes == term.resource_ledger.entries == 0


def test_production_growing_jet_does_not_open_a_band(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.polynomials.primary_jet import primary_jet_pair
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.xor_rev8.growing_cartier import (
        GrowingCartierSource,
        issue_growing_cartier,
    )

    seed = int("1254", 8)
    index = 2**1024 + 17
    query = Xor2Rev8TermQuery(
        seed=seed, index=index, max_state_bits=512, max_fallback_steps=0
    )
    source = issue_growing_cartier(seed)
    assert source is not None
    expected = primary_jet_pair(source.band(index, 100, 4096, ResourceLedger()), 16)

    def forbidden(*args: object) -> None:
        raise AssertionError("growing digit band reopened")

    monkeypatch.setattr(GrowingCartierSource, "band", forbidden)
    term = XorRev8Term(query, None, None)
    assert term.read_hermite_band(100, 4096) == expected
    assert term.resource_ledger.counters["xor_rev8_growing_hermite_calls"] == 1
