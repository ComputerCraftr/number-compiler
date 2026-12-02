"""Independent ordered digit and carry checks for octal block actions."""

import random

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger


def literal(
    symbols: list[int], mode: int, carry: tuple[int, ...]
) -> tuple[list[int], tuple[int, ...], int]:
    result = []
    for symbol in symbols:
        x, y = divmod(symbol, 8)
        if mode == 93:
            c9, d9 = divmod(9 * y + carry[0], 8)
            c3, d3 = divmod(3 * y + carry[1], 8)
            carry = c9, c3
            result.append(d9 ^ d3)
        else:
            c, digit = divmod(mode * y + carry[0], 8)
            carry = (c,)
            result.append(x ^ digit)
    extent = next((i + 1 for i in reversed(range(len(result))) if result[i]), 0)
    return result, carry, extent


@pytest.mark.parametrize("mode", (2, 3, 93))
def test_ordered_blocks_match_literal_and_all_inlets(mode: int) -> None:
    randomizer = random.Random(170)
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "oct-test", "oct-test")
    action = OctalSpatialAction(arena, mode)
    try:
        for _ in range(100):
            symbols = [
                randomizer.randrange(64) for _ in range(randomizer.randrange(1, 40))
            ]
            cut = randomizer.randrange(len(symbols) + 1)
            lower = arena.concat_many(arena.terminal(x) for x in symbols[:cut])
            upper = arena.concat_many(arena.terminal(x) for x in symbols[cut:])
            root = arena.concat(lower, upper)
            inlets = (
                ((a, b) for a in range(9) for b in range(3))
                if mode == 93
                else ((a,) for a in range(mode))
            )
            for carry in inlets:
                expected, outgoing, extent = literal(symbols, mode, carry)
                result = action.apply(root, carry)
                assert result.carry == outgoing and result.extent == extent
                assert [
                    symbol_at(arena, result.root, j) for j in range(len(symbols))
                ] == expected
                left = action.apply(lower, carry)
                right = action.apply(upper, left.carry)
                assert right.carry == outgoing
                assert [symbol_at(arena, left.root, j) for j in range(cut)] + [
                    symbol_at(arena, right.root, j) for j in range(len(symbols) - cut)
                ] == expected
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("mode", (2, 3, 93))
def test_huge_repeated_action_keeps_a_compact_grammar(mode: int) -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "oct-huge", "oct-huge")
    action = OctalSpatialAction(arena, mode)
    try:
        motif = [1, 18, 63, 5, 42, 33, 16, 4]
        pattern = arena.concat_many(arena.terminal(x) for x in motif)
        root = arena.repeat(pattern, 2**128)
        result = action.apply(root, (0, 0) if mode == 93 else (0,))
        assert arena.nodes[result.root].length == 8 * 2**128
        assert len(arena.nodes) < 2000
        expected, _, _ = literal(motif * 12, mode, (0, 0) if mode == 93 else (0,))
        assert [symbol_at(arena, result.root, i) for i in range(96)] == expected
        before = len(arena.nodes)
        assert action.apply(root, (0, 0) if mode == 93 else (0,)) == result
        assert len(arena.nodes) == before
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_tight_work_budget_refuses_and_releases_reservation() -> None:
    ledger = ResourceLedger(max_nodes=20)
    arena = LedgerSLPArena(ledger, "oct-limit", "oct-limit")
    action = OctalSpatialAction(arena, 3)
    try:
        root = arena.concat(arena.terminal(1), arena.terminal(2))
        before = ledger.nodes
        with pytest.raises(BlockContextBudgetExceeded):
            action.apply(root)
        assert ledger.nodes >= before
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0
