"""Independent physical checks of source-linear shrinking chart admission."""

import pytest

from number_compiler.api.query_types import Xor2Rev8TermQuery
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.shrinking_chart import issue_shrinking_chart
from number_compiler.sequences.xor_rev8.term import XorRev8Term
from tests.sequences.xor_rev8.literal import xor_oct_step

_LONG_SEED = int("1303632136535276276500127305327322741231012426405227231700542770", 8)


def test_source_linear_masks_match_literal_shrinking_prefixes() -> None:
    for seed in range(1, 8**4):
        value = seed
        rows = [value]
        for _ in range(12):
            value = xor_oct_step(value, 2)
            rows.append(value)
        for target in (1, 3, 12):
            result = issue_shrinking_chart(seed, target, ResourceLedger())
            if result is not None:
                offset, actual = result
                assert 0 < offset <= target
                assert actual == rows[offset]


@pytest.mark.parametrize("index", (33, 39, 40))
@pytest.mark.parametrize("fallback_steps", (0, 32))
def test_requested_source_chart_with_limited_literal_budget(
    index: int, fallback_steps: int
) -> None:
    value = _LONG_SEED
    for _ in range(index):
        value = xor_oct_step(value, 2)
    term = XorRev8Term(
        Xor2Rev8TermQuery(
            index=index,
            seed=_LONG_SEED,
            max_fallback_steps=fallback_steps,
            max_state_bits=512,
        ),
        None,
        None,
    )
    assert term.materialize(max_bits=512) == value
    counters = term.resource_ledger.counters
    assert counters["xor_rev8_shrinking_chart_ticks"] == index
    assert counters["xor_rev8_shrinking_chart_boundary_checks"] == 4 * index
    assert counters["xor_rev8_shrinking_chart_linear_cells"] > 0
    assert not counters.get("xor_rev8_literal_steps")


def test_huge_query_uses_the_checked_tick_40_anchor() -> None:
    query = Xor2Rev8TermQuery(
        index=2**4096 + 17,
        seed=_LONG_SEED,
        max_fallback_steps=32,
        max_state_bits=512,
    )
    term = XorRev8Term(query, None, None)
    digits = term.read_digit_band(0, 24)
    assert "".join(map(str, reversed(digits))) == "505421636674363666667420"
    counters = term.resource_ledger.counters
    assert counters["xor_rev8_shrinking_chart_ticks"] == 40
    assert counters["xor_rev8_chart_entry_admissions"] == 1
    assert not counters.get("xor_rev8_literal_steps")


def test_chart_refusal_preserves_budget() -> None:
    query = Xor2Rev8TermQuery(
        index=40, seed=_LONG_SEED, max_fallback_steps=32, max_state_bits=512
    )
    term = XorRev8Term(query, 5, 0)
    with pytest.raises(BlockContextBudgetExceeded):
        term.read_digit_band(0, 1)
    assert term.resource_ledger.nodes == term.resource_ledger.entries == 0
