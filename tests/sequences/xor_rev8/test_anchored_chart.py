"""Physical bounded entries into source-issued xor2 actions."""

import pytest

from number_compiler.api.query_types import Xor2Rev8TermQuery
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.xor_rev8.term import XorRev8Term
from tests.sequences.xor_rev8.literal import xor_oct_step


@pytest.mark.parametrize("word", ("6", "7", "112", "224", "3202516"))
def test_bounded_source_entry_matches_independent_physical_rows(word: str) -> None:
    seed = int(word, 8)
    value = seed
    for _ in range(64):
        value = xor_oct_step(value, 2)
    query = Xor2Rev8TermQuery(
        seed=seed, index=64, max_fallback_steps=32, max_state_bits=512
    )
    term = XorRev8Term(query, None, None)
    assert term.read_digit_band(0, 32) == tuple(
        (value >> (3 * position)) & 7 for position in range(32)
    )
    work = term.resource_ledger.counters
    assert work["xor_rev8_chart_entry_admissions"] == 1
    assert 0 < work["xor_rev8_chart_entry_steps"] <= 32
    assert work["xor_rev8_chart_entry_digits"] > 0
    assert not work.get("xor_rev8_literal_steps")


@pytest.mark.parametrize(("word", "max_steps"), (("6", 0), ("3202516", 5)))
def test_short_entry_budget_stays_refused(word: str, max_steps: int) -> None:
    query = Xor2Rev8TermQuery(
        seed=int(word, 8),
        index=64,
        max_fallback_steps=max_steps,
        max_state_bits=512,
    )
    term = XorRev8Term(query, None, None)
    with pytest.raises(BlockContextBudgetExceeded):
        term.read_digit_band(0, 1)
    assert term.resource_ledger.nodes == term.resource_ledger.entries == 0
