"""Actual power-of-five intervals receiving exact mod-25 contexts."""

from __future__ import annotations

from random import Random
from typing import Never

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlock,
    Pow5OrderedBlockSource,
)
from tests.support.private_attributes import private_test_attribute


def _multiply(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    a, b, c, d = left
    e, f, g, h = right
    return (
        (a * e + b * g) % 25,
        (a * f + b * h) % 25,
        (c * e + d * g) % 25,
        (c * f + d * h) % 25,
    )


def _literal(context: tuple[int, ...], lower: tuple[str, ...]) -> tuple[int, ...]:
    product: tuple[int, ...] = (1, 0, 0, 1)
    for word in lower:
        product = _multiply(product, context)
        for digit in word:
            product = _multiply(product, (int(digit) + 1, 1, 1, 0))
    return product


def test_distinct_lifts_reuse_real_source_intervals(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # Source starts at 5^1. These slices select "5", "25" and "125".
    source_words = ("5", "25", "125")
    slices = ((0, 1), (1, 2), (3, 3))
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger) as source:
        block = source.next_block(8, 100)
        baseline = (2, 1, 1, 0)
        with block.context_action(slices, baseline) as action:
            assert action.project(baseline) == _literal(baseline, source_words)

            def forbidden(*_args: object, **_kwargs: object) -> Never:
                raise AssertionError("a warm lift reopened its lower intervals")

            monkeypatch.setattr(Pow5OrderedBlock, "segment", forbidden)
            for x in range(5):
                for y in range(5):
                    for z in range(5):
                        jet = (1 + 5 * x, 5 * y, 5 * z, 1 - 5 * x)
                        context = _multiply(jet, baseline)
                        assert action.project(context) == _literal(
                            context, source_words
                        )
            with pytest.raises(ValueError, match="phase"):
                action.project((3, 1, 1, 0))
            with pytest.raises(ValueError, match="determinant"):
                action.project((7, 1, 1, 5))
        with pytest.raises(ValueError, match="closed"):
            action.project(baseline)
    assert ledger.nodes == ledger.entries == 0


def test_context_joins_compose_retained_lower_intervals(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger) as source:
        block = source.next_block(8, 100)
        baseline = (2, 1, 1, 0)
        with (
            block.context_action(((0, 1),), baseline) as left,
            block.context_action(((1, 2),), baseline) as middle,
            block.context_action(((3, 3),), baseline) as right,
            block.context_action(((3, 3),), (7, 1, 1, 0)) as changed,
        ):

            def forbidden(*_args: object, **_kwargs: object) -> Never:
                raise AssertionError("a context join reopened its lower intervals")

            monkeypatch.setattr(Pow5OrderedBlock, "segment", forbidden)
            with (
                left.then(middle) as prefix,
                middle.then(right) as suffix,
                prefix.then(right) as chronological,
                left.then(suffix) as regrouped,
            ):
                for offset in range(5):
                    context = (2 + 5 * offset, 1, 1, 0)
                    expected = _literal(context, ("5", "25", "125"))
                    assert chronological.project(context) == expected
                    assert regrouped.project(context) == expected
            with pytest.raises(ValueError, match="chronological"):
                middle.then(left)
            with pytest.raises(ValueError, match="baseline"):
                left.then(changed)
    assert ledger.nodes == ledger.entries == 0


def test_equal_source_products_keep_distinct_receiving_lifts(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # These reversed words occur in one physical power-of-five row. Their
    # baseline products agree, but adding five to the same receiving shear
    # distinguishes their ordered responses.
    digits = str(5**871)
    words = ("24220", "02242")
    starts = tuple(digits.index(word) for word in words)
    slices = tuple(tuple((start + index, 1) for index in range(5)) for start in starts)
    baseline = (1, 4, 0, 1)
    lifted = (1, 9, 0, 1)
    expected = tuple(_literal(lifted, tuple(word)) for word in words)
    assert _literal(baseline, tuple(words[0])) == _literal(baseline, tuple(words[1]))
    assert expected == ((5, 24, 14, 17), (5, 14, 24, 17))

    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.row_digits(870, max_bits=3000)
        block = source.next_block(1, 100000)
        with (
            block.context_action(slices[0], baseline) as first,
            block.context_action(slices[1], baseline) as second,
        ):
            assert first.project(baseline) == second.project(baseline)

            def forbidden(*_args: object, **_kwargs: object) -> Never:
                raise AssertionError("receiving lift reopened its source intervals")

            monkeypatch.setattr(Pow5OrderedBlock, "segment", forbidden)
            assert (first.project(lifted), second.project(lifted)) == expected
    assert ledger.nodes == ledger.entries == 0


def test_context_order_source_revocation_and_budget() -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger) as source:
        block = source.next_block(8, 100)
        for slices in (((1, 2), (0, 1)), ((0, 3), (2, 1)), ((0, 0),)):
            with pytest.raises(ValueError):
                block.context_action(slices, (2, 1, 1, 0))
        with pytest.raises(ValueError, match="invertible"):
            block.context_action(((0, 1),), (5, 0, 0, 1))
        available = ledger.max_nodes
        ledger.max_nodes = ledger.nodes
        try:
            with pytest.raises(BlockContextBudgetExceeded):
                block.context_action(((0, 1),), (2, 1, 1, 0))
        finally:
            ledger.max_nodes = available
        action = block.context_action(((0, 1),), (2, 1, 1, 0))
        original = private_test_attribute(action, "_product")
        object.__setattr__(action, "_product", (0, 0, 0, 0))
        try:
            with pytest.raises(ValueError, match="altered"):
                action.project((7, 1, 1, 0))
        finally:
            object.__setattr__(action, "_product", original)
        source.next_block(1, 100)
        with pytest.raises(ValueError, match="stale or foreign"):
            action.project((7, 1, 1, 0))
        action.close()
    assert ledger.nodes == ledger.entries == 0


def test_context_reuse_does_not_register_per_action_owners() -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger) as source:
        block = source.next_block(8, 100)
        owners = ledger.owner_count
        for _ in range(50):
            with block.context_action(((0, 1),), (2, 1, 1, 0)) as action:
                assert action.project((7, 1, 1, 0)) == _literal((7, 1, 1, 0), ("5",))
            assert ledger.owner_count == owners
        available = ledger.max_nodes
        ledger.max_nodes = ledger.nodes
        try:
            for _ in range(5):
                with pytest.raises(BlockContextBudgetExceeded):
                    block.context_action(((0, 1),), (2, 1, 1, 0))
            assert ledger.owner_count == owners
        finally:
            ledger.max_nodes = available
    assert ledger.nodes == ledger.entries == 0


def test_context_lifts_match_exact_products_for_many_source_intervals() -> None:
    rng = Random(2600)
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger) as source:
        block = source.next_block(12, 100)
        digits = "".join(str(5**power) for power in range(1, 8))
        assert block.coefficient_count == len(digits)
        for _ in range(200):
            lengths = [rng.randrange(1, 5) for _ in range(4)]
            cuts: list[tuple[int, int]] = []
            offset = rng.randrange(3)
            for length in lengths:
                cuts.append((offset, length))
                offset += length
            words = tuple(digits[start : start + length] for start, length in cuts)
            baseline = (2, 1, 1, 0)
            with block.context_action(tuple(cuts), baseline) as action:
                for _ in range(7):
                    x, y, z = (rng.randrange(5) for _ in range(3))
                    context = _multiply((1 + 5 * x, 5 * y, 5 * z, 1 - 5 * x), baseline)
                    assert action.project(context) == _literal(context, words)
    assert ledger.nodes == ledger.entries == 0
