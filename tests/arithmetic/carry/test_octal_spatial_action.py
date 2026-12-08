"""Independent ordered digit and carry checks for octal block actions."""

import random
from collections.abc import Generator, Iterator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass

import pytest

import number_compiler.arithmetic.carry.octal_spatial_action as octal_actions
from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.carry.octal_spatial_action import (
    OctalBlockResult,
    OctalSpatialAction,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import OwnedMemo, ResourceLedger


def literal(
    symbols: Sequence[int], mode: int, carry: tuple[int, ...]
) -> tuple[list[int], tuple[int, ...], int]:
    result: list[int] = []
    carries = list(carry)
    for symbol in symbols:
        x, y = divmod(symbol, 8)
        if mode == 93:
            c9, d9 = divmod(9 * y + carries[0], 8)
            c3, d3 = divmod(3 * y + carries[1], 8)
            carries = [c9, c3]
            result.append(d9 ^ d3)
        else:
            c, digit = divmod(mode * y + carries[0], 8)
            carries = [c]
            result.append(x ^ digit)
    extent = next((i + 1 for i in reversed(range(len(result))) if result[i]), 0)
    return result, tuple(carries), extent


_JOIN_PAIRS = (11, 29, 53, 4, 7, 35, 2)


@dataclass(frozen=True)
class RetainedJoin:
    ledger: ResourceLedger
    arena: LedgerSLPArena
    action: OctalSpatialAction
    root: int
    children: tuple[int, int]
    child_results: tuple[OctalBlockResult, OctalBlockResult]


@contextmanager
def retained_join(mode: int = 3) -> Generator[RetainedJoin, None, None]:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-retained-join", "test")
    action = OctalSpatialAction(arena, mode)
    try:
        left = arena.word(_JOIN_PAIRS[:3])
        right = arena.word(_JOIN_PAIRS[3:])
        root = arena.concat(left, right)
        inlet = (0, 0) if mode == 93 else (0,)
        children = action.apply(left, inlet), action.apply(right, inlet)
        yield RetainedJoin(ledger, arena, action, root, (left, right), children)
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def assert_literal_join(
    arena: LedgerSLPArena, result: OctalBlockResult, mode: int, inlet: tuple[int, ...]
) -> None:
    digits, carry, extent = literal(_JOIN_PAIRS, mode, inlet)
    assert list(arena.materialize(result.root)) == digits
    assert (result.carry, result.extent) == (carry, extent)


def octal_inlets(mode: int) -> Iterator[tuple[int, ...]]:
    if mode == 93:
        return ((a, b) for a in range(9) for b in range(3))
    return ((a,) for a in range(mode))


@pytest.mark.parametrize("mode", (2, 3, 93))
def test_retained_children_join_before_scheduling_and_keep_ordered_carries(
    mode: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    with retained_join(mode) as join:
        leaf_work = join.ledger.counters["xor_rev8_spatial_leaf_actions"]

        def forbidden(*args: object, **kwargs: object) -> None:
            pytest.fail("a complete retained child action was scheduled again")

        monkeypatch.setattr(octal_actions, "_schedule_children", forbidden)
        for inlet in octal_inlets(mode):
            result = join.action.apply(join.root, inlet)
            assert_literal_join(join.arena, result, mode, inlet)
        assert join.ledger.counters["xor_rev8_spatial_retained_child_joins"] == 1
        assert join.ledger.counters["xor_rev8_spatial_leaf_actions"] == leaf_work
        with pytest.raises(ValueError, match="carr"):
            join.action.apply(join.root, (3,))
        join.action.multiplier = 2 if mode == 3 else 3
        with pytest.raises(RuntimeError, match="source binding"):
            join.action.apply(join.root, (0, 0) if mode == 93 else (0,))


def test_retained_child_join_retries_after_refused_parent_publication(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with retained_join() as join:
        ledger, arena, action, root = join.ledger, join.arena, join.action, join.root
        action_owner = next(
            account.owner
            for account in ledger.inventory()
            if account.name == f"xor-octal-blocks-{action.multiplier}"
        )
        original = OwnedMemo[object, object].__setitem__
        refused_memos: list[OwnedMemo[object, object]] = []

        def refuse_parent(
            memo: OwnedMemo[object, object], key: object, value: object
        ) -> None:
            if memo.ledger is ledger and memo.owner == action_owner and key == root:
                refused_memos.append(memo)
                raise BlockContextBudgetExceeded("injected parent publication refusal")
            original(memo, key, value)

        before = ledger.counters["xor_rev8_spatial_leaf_actions"]
        generation = arena.node_id_generation
        before_nodes = len(arena.nodes)
        before_entries = ledger.entries
        before_usage = ledger.account_usage(action_owner)
        with monkeypatch.context() as fault:
            fault.setattr(OwnedMemo, "__setitem__", refuse_parent)
            with pytest.raises(BlockContextBudgetExceeded, match="publication"):
                action.apply(root)
        assert len(refused_memos) == 1
        assert root not in refused_memos[0]
        assert arena.node_id_generation == generation
        assert ledger.account_usage(action_owner) == before_usage
        # The concat interner may retain complete, independently usable nodes.
        # Each has one arena entry and one interner entry.
        assert ledger.entries - before_entries == 2 * (len(arena.nodes) - before_nodes)
        assert (
            tuple(action.apply(child) for child in join.children) == join.child_results
        )
        assert join.child_results[0].root != join.child_results[1].root
        retained_nodes = len(arena.nodes)
        result = action.apply(root)
        assert len(arena.nodes) == retained_nodes
        assert_literal_join(arena, result, 3, (0,))
        assert ledger.counters["xor_rev8_spatial_leaf_actions"] == before
        assert ledger.counters["xor_rev8_spatial_retained_child_joins"] == 1


@pytest.mark.parametrize("limit", ("entries", "nodes"))
@pytest.mark.parametrize("available", (0, 1, 3, 6))
def test_retained_child_join_refuses_before_partial_interning(
    limit: str,
    available: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with retained_join() as join:
        ledger, arena, action, root = join.ledger, join.arena, join.action, join.root
        action_owner = next(
            account.owner
            for account in ledger.inventory()
            if account.name == f"xor-octal-blocks-{action.multiplier}"
        )
        original = OwnedMemo[object, object].__getitem__
        observed_memos: list[OwnedMemo[object, object]] = []

        def observe(memo: OwnedMemo[object, object], key: object) -> object:
            if memo.ledger is ledger and memo.owner == action_owner:
                observed_memos.append(memo)
            return original(memo, key)

        with monkeypatch.context() as probe:
            probe.setattr(OwnedMemo, "__getitem__", observe)
            assert action.apply(join.children[0]) == join.child_results[0]
        assert observed_memos
        action_memo = observed_memos[0]
        assert root not in action_memo
        before = (ledger.entries, ledger.nodes, len(arena.nodes))
        generation = arena.node_id_generation
        if limit == "entries":
            ledger.max_cache_entries = ledger.entries + available
        else:
            ledger.max_nodes = ledger.nodes + 5 * 3 + available
        with pytest.raises(BlockContextBudgetExceeded):
            action.apply(root)
        assert (ledger.entries, ledger.nodes, len(arena.nodes)) == before
        assert arena.node_id_generation == generation
        assert root not in action_memo
        assert (
            tuple(action.apply(child) for child in join.children) == join.child_results
        )
        ledger.max_cache_entries = None
        ledger.max_nodes = None
        assert_literal_join(arena, action.apply(root), 3, (0,))


def test_retained_child_join_accepts_the_exact_publication_capacity() -> None:
    with retained_join() as join:
        ledger = join.ledger
        # Three new interned concat nodes and the complete three-inlet memo.
        ledger.max_cache_entries = ledger.entries + 7
        ledger.max_nodes = ledger.nodes + 5 * 3 + 3 + 9
        result = join.action.apply(join.root)
        assert_literal_join(join.arena, result, 3, (0,))
        assert ledger.entries == ledger.max_cache_entries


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
            for carry in octal_inlets(mode):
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


@pytest.mark.parametrize("multiplier", (2, 3))
def test_reflected_carry_charts_compose_at_the_same_seam(multiplier: int) -> None:
    randomizer = random.Random(318)
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "oct-reflected", "oct-reflected")
    action = OctalSpatialAction(arena, multiplier)
    try:
        for _ in range(500):
            pairs = [
                randomizer.randrange(64) for _ in range(randomizer.randrange(1, 28))
            ]
            split = randomizer.randrange(len(pairs) + 1)
            lower, upper = arena.word(pairs[:split]), arena.word(pairs[split:])
            root = arena.concat(lower, upper)
            reversed_pairs = [(pair % 8) * 8 + pair // 8 for pair in reversed(pairs)]
            for first in range(multiplier):
                for second in range(multiplier):
                    result = action.apply_reflected(root, (first,), (second,))
                    expected, outgoing, extent = literal(pairs, multiplier, (first,))
                    reflected, reverse_out, reverse_extent = literal(
                        reversed_pairs, multiplier, (second,)
                    )
                    assert (result.forward.carry, result.forward.extent) == (
                        outgoing,
                        extent,
                    )
                    assert (result.reflected.carry, result.reflected.extent) == (
                        reverse_out,
                        reverse_extent,
                    )
                    assert list(arena.materialize(result.forward.root)) == expected
                    assert list(arena.materialize(result.reflected.root)) == reflected
                    right = action.apply_reflected(upper, (first,), (second,))
                    left = action.apply_reflected(
                        lower, (first,), right.reflected.carry
                    )
                    assert left.reflected.carry == result.reflected.carry
                    assert (
                        list(arena.materialize(right.reflected.root))
                        + list(arena.materialize(left.reflected.root))
                        == reflected
                    )
            before = ledger.counters["xor_rev8_spatial_reflection_builds"]
            action.apply_reflected(root)
            assert ledger.counters["xor_rev8_spatial_reflection_builds"] == before
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_reflected_action_keeps_astronomical_repeat_compact() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "oct-reflected-large", "oct-reflected")
    action = OctalSpatialAction(arena, 3)
    try:
        motif = (7, 12, 51, 4, 33, 18, 62, 25)
        root = arena.repeat(arena.word(motif), 2**258)
        result = action.apply_reflected(root, (1,), (2,))
        assert arena.nodes[result.forward.root].length == 8 * 2**258
        assert arena.nodes[result.reflected.root].length == 8 * 2**258
        literal_forward = literal(list(motif) * 12, 3, (1,))[0]
        mirror = [(pair % 8) * 8 + pair // 8 for pair in reversed(motif)]
        literal_reflected = literal(mirror * 12, 3, (2,))[0]
        assert [
            symbol_at(arena, result.forward.root, i) for i in range(96)
        ] == literal_forward
        assert [
            symbol_at(arena, result.reflected.root, i) for i in range(96)
        ] == literal_reflected
        builds = ledger.counters["xor_rev8_spatial_reflection_builds"]
        assert action.apply_reflected(root, (1,), (2,)) == result
        assert ledger.counters["xor_rev8_spatial_reflection_builds"] == builds
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_reflected_action_rejects_a_foreign_carry_before_either_sweep() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "oct-reflected-guard", "oct-reflected")
    action = OctalSpatialAction(arena, 3)
    try:
        root = arena.word((7, 25, 42))
        with pytest.raises(ValueError, match="carry"):
            action.apply_reflected(root, (0,), (3,))
        assert "xor_rev8_spatial_summary_builds" not in ledger.counters
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_paired_products_preserve_both_directional_carries() -> None:
    pairs = [11, 29, 53, 4, 7, 35, 2]
    reflected_pairs = [(pair % 8) * 8 + pair // 8 for pair in reversed(pairs)]
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "oct-reflected-paired", "oct-reflected")
    action = OctalSpatialAction(arena, 93)
    try:
        root = arena.word(pairs)
        for c9 in range(9):
            for c3 in range(3):
                for reverse_c9 in range(9):
                    for reverse_c3 in range(3):
                        forward = (c9, c3)
                        reverse = (reverse_c9, reverse_c3)
                        result = action.apply_reflected(root, forward, reverse)
                        expected, outgoing, extent = literal(pairs, 93, forward)
                        other, other_outgoing, other_extent = literal(
                            reflected_pairs, 93, reverse
                        )
                        assert list(arena.materialize(result.forward.root)) == expected
                        assert (result.forward.carry, result.forward.extent) == (
                            outgoing,
                            extent,
                        )
                        assert list(arena.materialize(result.reflected.root)) == other
                        assert (result.reflected.carry, result.reflected.extent) == (
                            other_outgoing,
                            other_extent,
                        )
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0
