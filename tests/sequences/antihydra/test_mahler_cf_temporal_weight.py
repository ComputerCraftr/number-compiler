"""Literal and source-authority controls for weighted temporal CF prefixes."""

from math import comb
from typing import Never

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlockSource,
)


def _literal(
    start: int, rows: int
) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]:
    product = (1, 0, 0, 1)
    coefficients = [[0] * 4 for _ in range(4)]
    for index in range(rows):
        for degree in range(4):
            for entry, value in enumerate(product):
                coefficients[degree][entry] = (
                    coefficients[degree][entry] + comb(index, degree) * value
                ) % 25
        row = pow(5, start + index, 100000)
        for digit in f"{row:05d}":
            a, b, c, d = product
            coefficient = int(digit) + 1
            product = ((a * coefficient + b) % 25, a, (c * coefficient + d) % 25, c)
    return product, tuple(tuple(row) for row in coefficients)


def test_weighted_wrap_and_astronomical_complement(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.row_digits(4, max_bits=100)
        block = source.next_block(1, 100, prefix_limit=1)
        with block.temporal_weighted_action() as action:
            source_rows, issue_joins = action.acquisition_work
            assert source_rows == 8 and issue_joins > 8

            def forbidden(*_args: object, **_kwargs: object) -> Never:
                raise AssertionError("retained action reopened source rows")

            monkeypatch.setattr(
                "number_compiler.sequences.antihydra.mahler_cf_temporal_weight.settled_interval",
                forbidden,
            )
            for rows in (0, 1, 7, 8, 9, 1200, 6000):
                result = action.prefix(rows)
                assert (result.endpoint, result.coefficients) == _literal(5, rows)
            assert action.prefix(8).endpoint == (15, 9, 6, 12)
            assert action.prefix(1200).coefficients[3] == (0, 20, 0, 5)
            assert action.prefix(6000).coefficients == ((0, 0, 0, 0),) * 4
            huge = action.prefix(6000 * 10**90 - 3)
            assert (huge.endpoint, huge.coefficients) == _literal(5, 5997)
            assert huge.coefficients[3] == (5, 15, 11, 20)
            assert huge.joins < 32
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("start", range(5, 13))
def test_weighted_action_respects_every_physical_start_phase(start: int) -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.row_digits(start - 1, max_bits=100)
        block = source.next_block(1, 100, prefix_limit=1)
        with block.temporal_weighted_action() as action:
            for rows in (0, 1, 7, 8, 11, 19):
                result = action.prefix(rows)
                assert (result.endpoint, result.coefficients) == _literal(start, rows)
    assert ledger.nodes == ledger.entries == 0


def test_weighted_action_rejects_stale_source_and_releases_reservations(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        early = source.next_block(1, 100, prefix_limit=1)
        with pytest.raises(ValueError, match="settled physical source"):
            early.temporal_weighted_action()
        source.row_digits(4, max_bits=100)
        block = source.next_block(1, 100, prefix_limit=1)
        available = ledger.max_nodes
        ledger.max_nodes = ledger.nodes
        try:
            with pytest.raises(BlockContextBudgetExceeded):
                block.temporal_weighted_action()
        finally:
            ledger.max_nodes = available
        with block.temporal_weighted_action() as action:
            with pytest.raises(ValueError):
                action.prefix(-1)
            with pytest.raises(ValueError, match="coordinate budget"):
                action.prefix(1 << 4096)
            with monkeypatch.context() as changed:
                changed.setattr(source, "_value", 9)
                with pytest.raises(ValueError, match="settled physical source"):
                    action.prefix(8)
            ledger.max_nodes = ledger.nodes - 1
            try:
                with pytest.raises(BlockContextBudgetExceeded):
                    action.prefix(8)
            finally:
                ledger.max_nodes = available
            source.next_block(1, 100, prefix_limit=1)
            with pytest.raises(ValueError, match="stale or foreign"):
                action.prefix(8)
        with pytest.raises(ValueError, match="closed"):
            action.prefix(8)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("rows,coefficients", ((1, 2), (2, 100)))
def test_weighted_action_requires_a_complete_single_row(
    rows: int, coefficients: int
) -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.row_digits(4, max_bits=100)
        block = source.next_block(rows, coefficients, prefix_limit=1)
        with pytest.raises(ValueError, match="settled physical source"):
            block.temporal_weighted_action()
    assert ledger.nodes == ledger.entries == 0
