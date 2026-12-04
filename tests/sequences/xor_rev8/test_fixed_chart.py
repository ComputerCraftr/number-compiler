"""Literal checks of the source-issued fixed-width xor2 chart."""

import pytest

from number_compiler.api.query_types import Xor2Rev8TermQuery
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.fixed_chart import issue_fixed_chart
from number_compiler.sequences.xor_rev8.padded_pair import PaddedPairSource
from number_compiler.sequences.xor_rev8.term import XorRev8Term
from tests.sequences.xor_rev8.literal import xor_oct_step


def test_every_admitted_small_source_agrees_with_literal_successors() -> None:
    accepted = 0
    for seed in range(1, 2048):
        source = issue_fixed_chart(seed, 32, ResourceLedger())
        if source is None:
            continue
        accepted += 1
        value = seed
        for index in range(40):
            digits = source.band(index, 0, source.width, ResourceLedger())
            assert sum(digit << (3 * i) for i, digit in enumerate(digits)) == value
            value = xor_oct_step(value, 2)
    assert accepted > 20


def test_bounded_small_sources_reach_a_physical_growth_guard_or_repeat() -> None:
    # The bounded census is independent of the source issuer. It checks
    # widths one through four, including leading and trailing zero changes.
    for seed in range(1, 8**4):
        width = len(format(seed, "o"))
        value = seed
        seen: set[int] = set()
        for _ in range(13 * width + 1):
            digits = format(value, "o")
            grows = bool(value & 4) and not (int(digits[0]) & 2)
            if grows or value in seen:
                break
            seen.add(value)
            value = xor_oct_step(value, 2)
        else:
            pytest.fail(f"seed {seed:o} exceeded its bounded entry interval")
        if seed & 1:
            assert grows
        else:
            initial_guard = bool(seed & 4) and not (int(format(seed, "o")[0]) & 2)
            assert grows == initial_guard


def test_dense_fixed_source_uses_one_checked_chart_for_huge_index() -> None:
    seed = int("1036303230520542", 8)
    index = 2**4096 + 17
    query = Xor2Rev8TermQuery(seed=seed, index=index, max_state_bits=128)
    term = XorRev8Term(query, None, None)
    digits = term.read_digit_band(0, 16)
    assert "".join(map(str, reversed(digits))) == "4747517504337542"
    assert term.resource_ledger.counters["xor_rev8_fixed_chart_admissions"] == 1
    assert term.resource_ledger.counters["xor_rev8_fixed_chart_checked_cells"] == 128
    assert not term.resource_ledger.counters.get("xor_rev8_literal_steps")


@pytest.mark.parametrize("word", ("6", "7", "112", "224", "3202516"))
def test_growing_or_unsettled_sources_refuse_the_fixed_chart(word: str) -> None:
    assert issue_fixed_chart(int(word, 8), 128, ResourceLedger()) is None


def test_failed_capacity_preserves_the_exact_fallback() -> None:
    seed = int("1036303230520542", 8)
    query = Xor2Rev8TermQuery(seed=seed, index=10**30, max_state_bits=128)
    term = XorRev8Term(query, 4, 0)
    with pytest.raises(BlockContextBudgetExceeded):
        term.read_digit_band(0, 1)
    assert term.resource_ledger.nodes == term.resource_ledger.entries == 0


def test_mutated_chart_cannot_authorize_another_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = int("1036303230520542", 8)
    original = PaddedPairSource.digit_at

    def altered(source: PaddedPairSource, index: int, position: int) -> int:
        digit = original(source, index, position)
        return digit ^ 1 if index == 0 and position == 0 else digit

    monkeypatch.setattr(PaddedPairSource, "digit_at", altered)
    assert issue_fixed_chart(seed, 128, ResourceLedger()) is None


def test_retained_source_refuses_a_mutated_binding() -> None:
    seed = int("1036303230520542", 8)
    query = Xor2Rev8TermQuery(seed=seed, index=10**30, max_state_bits=128)
    term = XorRev8Term(query, None, None)
    term.read_digit_band(0, 1)
    source: object = object.__getattribute__(term, "_issued")
    assert isinstance(source, PaddedPairSource)
    object.__setattr__(source, "seed", seed ^ 1)
    with pytest.raises(ValueError, match="binding changed"):
        term.read_digit_band(0, 1)


def test_failed_publication_releases_the_fixed_chart_and_retries(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = int("1036303230520542", 8)
    query = Xor2Rev8TermQuery(seed=seed, index=10**30, max_state_bits=128)
    term = XorRev8Term(query, None, None)
    bump = ResourceLedger.bump

    def fail_publication(ledger: ResourceLedger, name: str, amount: int = 1) -> None:
        if name == "xor_rev8_fixed_chart_admissions":
            raise RuntimeError("failed publication")
        bump(ledger, name, amount)

    with monkeypatch.context() as guard:
        guard.setattr(ResourceLedger, "bump", fail_publication)
        with pytest.raises(RuntimeError, match="failed publication"):
            term.read_digit_band(0, 1)
        assert term.resource_ledger.nodes == term.resource_ledger.entries == 0
    assert len(term.read_digit_band(0, 1)) == 1
    assert term.resource_ledger.counters["xor_rev8_fixed_chart_admissions"] == 1
