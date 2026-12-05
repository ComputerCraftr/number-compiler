"""Source-issued, one-pair defect edge with exact fallback controls."""

from collections.abc import Callable
from random import Random

import pytest

from devtools.verification.oracles.sequence_arithmetic import reverse_multiply_literal
from number_compiler.arithmetic.automata import reflected_translation
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.source_adapter import (
    DoubleReverseSourceAdapter,
)
from number_compiler.sequences.double_reverse.source_types import DoubleReverseSource
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)
from tests.support.private_attributes import private_test_attribute


def _load_local_action() -> Callable[[int, int, int, int], object]:
    action = private_test_attribute(reflected_translation, "_local")
    assert callable(action)
    return action


_LOCAL_ACTION = _load_local_action()


def _issued_source(term: DoubleReverseTerm) -> DoubleReverseSource:
    source = private_test_attribute(term, "_source")
    assert isinstance(source, DoubleReverseSource)
    return source


def _local(multiplier: int, left: int, middle: int, right: int) -> int:
    result: object = _LOCAL_ACTION(multiplier, left, middle, right)
    assert type(result) is int
    return result


def _source(first: str, last: str, pairs: int) -> str:
    rng = Random(71)
    word = "".join(
        rng.choice(("029703297", "029702967")) for _ in range(2 * (pairs + 8))
    )
    digits = word[::-1]
    cells = [int(digits[i]) + 10 * int(digits[i + 1]) for i in range(0, len(digits), 2)]
    defect = 2 * pairs + 4
    cells[defect] = (cells[defect] + 13) % 100
    return first + "".join(f"{cell:02d}" for cell in reversed(cells)) + last


@pytest.mark.parametrize(
    "edges", (("17", "42"), ("17", "68"), ("48", "42"), ("49", "88"))
)
@pytest.mark.parametrize("pairs", (8, 16, 32))
def test_source_defect_projects_only_edge_without_temporal_rows(
    monkeypatch: pytest.MonkeyPatch, edges: tuple[str, str], pairs: int
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_DEFECT", "1")
    source = _source(*edges, pairs)
    expected = str(reverse_multiply_literal(int(source), 2 * pairs, 2))
    term = DoubleReverseTerm(int(source), 2 * pairs)
    try:
        receipt = _issued_source(term).defect_edge
        assert receipt is not None
        phase, position, width, pair = receipt
        assert width == len(expected)
        assert phase in range(4)
        assert (pair % 10, pair // 10) == (
            int(expected[-position - 1]),
            int(expected[-position - 2]),
        )

        def forbidden(*_args: object, **_kwargs: object) -> int:
            pytest.fail("admitted defect edge expanded a temporal child")

        monkeypatch.setattr(DoubleReverseSourceAdapter, "_apply_word", forbidden)
        monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_stencil", forbidden)
        monkeypatch.setattr(
            "number_compiler.sequences.double_reverse.defect_source.issue_defect_edge",
            forbidden,
        )
        before = dict(term.resource_ledger.counters)
        for _ in range(2):
            assert term.digit(position) == pair % 10
            assert term.digit(position + 1) == pair // 10
            assert term.read_digit_band(position, 2) == (pair % 10, pair // 10)
        after = term.resource_ledger.counters
        assert after["reflected_strip_defect_hits"] == 4
        assert after["reflected_strip_defect_band_hits"] == 2
        assert (
            after["reflected_strip_defect_nodes"]
            == before["reflected_strip_defect_nodes"]
        )
        assert (
            after["reflected_strip_defect_interval_visits"]
            == before["reflected_strip_defect_interval_visits"]
        )
        assert term.published_image is None
        assert after.get("double_reverse_pointed_stencil_tiles", 0) == 0
        assert after.get("double_reverse_native_dense_word_updates", 0) == 0
    finally:
        term.dispose()
    assert term.resource_ledger.nodes == term.resource_ledger.entries == 0


def test_source_refuses_unrelated_defects_and_falls_back_exactly(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_DEFECT", "1")
    source = _source("17", "68", 16)
    altered = source[:60] + "5555" + source[64:]
    term = DoubleReverseTerm(int(altered), 32)
    try:
        assert _issued_source(term).defect_edge is None
        expected = str(reverse_multiply_literal(int(altered), 32, 2))
        assert term.digit(60) == int(expected[-61])
        assert "reflected_strip_defect_hits" not in term.resource_ledger.counters
    finally:
        term.dispose()


def test_source_receipt_tampering_is_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_DEFECT", "1")
    source = _source("17", "68", 16)
    term = DoubleReverseTerm(int(source), 32)
    try:
        receipt = _issued_source(term).defect_edge
        assert receipt is not None
        phase, position, width, pair = receipt
        object.__setattr__(
            _issued_source(term),
            "defect_edge",
            (phase, position, width, (pair + 1) % 100),
        )
        with pytest.raises(ValueError, match="source binding"):
            term.digit(position)
    finally:
        term.dispose()


def test_disabled_opt_in_and_tight_budget_retain_exact_result(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = _source("17", "68", 8)
    expected = str(reverse_multiply_literal(int(source), 16, 2))
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_REFLECTED_DEFECT", raising=False)
    disabled = DoubleReverseTerm(int(source), 16)
    try:
        assert _issued_source(disabled).defect_edge is None
        assert disabled.digit(38) == int(expected[-39])
    finally:
        disabled.dispose()
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_DEFECT", "1")
    limited = DoubleReverseTerm(int(source), 16, max_context_nodes=6000)
    try:
        assert _issued_source(limited).defect_edge is None
        assert limited.digit(38) == int(expected[-39])
    finally:
        limited.dispose()


def test_bad_triples_confined_to_one_pair_are_locally_verified() -> None:
    source = _source("17", "68", 16)
    bad = [
        i
        for i in range(4, len(source) - 4)
        if _local(2, *map(int, source[i - 1 : i + 2])) != int(source[i + 1])
    ]
    assert bad and max(bad) - min(bad) <= 3


def test_off_edge_and_zero_suffix_preserve_exact_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_DEFECT", "1")
    source = _source("17", "68", 16)
    term = DoubleReverseTerm(int(source), 32)
    try:
        receipt = _issued_source(term).defect_edge
        assert receipt is not None
        position = receipt[1] + 3
        expected = str(reverse_multiply_literal(int(source), 32, 2))
        assert term.digit(position) == int(expected[-position - 1])
        assert "reflected_strip_defect_hits" not in term.resource_ledger.counters
    finally:
        term.dispose()
    ending_in_zero = source[:-1] + "0"
    fallback = DoubleReverseTerm(int(ending_in_zero), 32)
    try:
        assert _issued_source(fallback).defect_edge is None
        expected = str(reverse_multiply_literal(int(ending_in_zero), 32, 2))
        assert fallback.digit(5) == int(expected[-6])
    finally:
        fallback.dispose()
