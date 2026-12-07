"""Recycled grammar indices cannot authorize stale temporal responses."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell


def test_rollback_recycles_slice_root_without_reusing_its_cached_output() -> None:
    with DoubleReverseTerm(173488, 4) as term:
        engine = term.temporal_engine
        arena = engine.arena
        stable = engine.scoped_handle(engine.source_root)
        for digit in range(10):
            arena.terminal(digit)
        checkpoint = len(arena.nodes)
        old = arena.word((2, 6, 6, 4, 7, 3, 7, 8))
        old_handle = engine.scoped_handle(old)
        assert arena.materialize(engine.part(old, 1, 7)) == (6, 6, 4, 7, 3, 7)
        arena.rollback_unpublished_suffix(checkpoint)
        new = arena.word((2, 8, 8, 3, 0, 0, 5, 9))
        assert new == old
        assert engine.root_of(stable) == engine.source_root
        with pytest.raises(ValueError, match="stale"):
            engine.root_of(old_handle)
        assert arena.materialize(engine.part(new, 1, 7)) == (8, 8, 3, 0, 0, 5)


def test_equal_content_reallocation_does_not_revive_a_stale_handle() -> None:
    with DoubleReverseTerm(173488, 4) as term:
        engine = term.temporal_engine
        arena = engine.arena
        for digit in range(10):
            arena.terminal(digit)
        checkpoint = len(arena.nodes)
        word = (2, 6, 6, 4, 7, 3, 7, 8)
        old = arena.word(word)
        old_handle = engine.scoped_handle(old)
        arena.rollback_unpublished_suffix(checkpoint)
        new = arena.word(word)
        assert new == old
        with pytest.raises(ValueError, match="stale"):
            engine.root_of(old_handle)
        assert engine.root_of(engine.scoped_handle(new)) == new


def test_recycled_cone_root_recomputes_its_ordered_stencil() -> None:
    with DoubleReverseTerm(173488, 4) as term:
        engine = term.temporal_engine
        arena = engine.arena
        for digit in range(10):
            arena.terminal(digit)
        checkpoint = len(arena.nodes)
        old = arena.word((0, 2, 5, 6))
        engine.cone_step_for_pointed_window(old, 1)
        arena.rollback_unpublished_suffix(checkpoint)
        new = arena.word((0, 5, 2, 7))
        assert new == old
        result = engine.cone_step_for_pointed_window(new, 1)
        assert arena.materialize(result) == (
            stencil_cell(0, 5, 2),
            stencil_cell(5, 2, 7),
        )


def test_cached_action_rejects_a_rolled_back_target() -> None:
    with DoubleReverseTerm(173488, 4) as term:
        engine = term.temporal_engine
        arena = engine.arena
        source = term.source_root
        phase = engine.certify(source)
        assert phase is not None
        checkpoint = len(arena.nodes)
        action = engine.advance_action(source, 2, phase)
        assert action.target.local_id >= checkpoint
        removed = tuple(arena.nodes[checkpoint:])
        arena.rollback_unpublished_suffix(checkpoint)
        for node in removed:
            if node.kind == "TERM":
                rebuilt = arena.terminal(node.symbol)
            elif node.kind == "CONCAT":
                rebuilt = arena.concat(node.left, node.right)
            else:
                assert node.kind == "REPEAT"
                rebuilt = arena.repeat(node.child, node.count)
            assert rebuilt == node.id
        with pytest.raises(ValueError):
            engine.advance_action(source, 2, phase)


def test_action_issued_before_rollback_remains_authorized() -> None:
    with DoubleReverseTerm(173488, 4) as term:
        engine = term.temporal_engine
        arena = engine.arena
        source = term.source_root
        phase = engine.certify(source)
        assert phase is not None
        action = engine.advance_action(source, 2, phase)
        checkpoint = len(arena.nodes)
        arena.word((9, 0, 2, 5, 6, 9))
        arena.rollback_unpublished_suffix(checkpoint)
        assert engine.advance_action(source, 2, phase) is action


@pytest.mark.parametrize("ticks", (32, 512))
def test_bounded_source_reuses_issued_action_before_native_acquisition(
    ticks: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    import platform

    from number_compiler.sequences.double_reverse import (
        temporal_carry_spacetime as carry,
    )

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1")
    monkeypatch.setattr(platform, "machine", lambda: "arm64")
    with DoubleReverseTerm(
        73,
        ticks,
        max_steps=ticks,
        max_state_bits=8192,
        max_context_nodes=1_000_000,
        max_cache_entries=100_000,
    ) as term:
        adapter = term.source_adapter
        engine = adapter.temporal_hashlife
        entry = adapter.certified_prefix_entry(
            ticks, max_prefix=16, require_even_remainder=True
        )
        assert entry.certified_phase is not None
        source = engine.root_of(entry.target)
        action = engine.advance_action(
            source, (ticks - entry.physical_steps) // 2, entry.certified_phase
        )
        target = engine.root_of(action.target)
        expected = 73
        for _ in range(ticks):
            expected = 2 * int(str(expected)[::-1])
        assert int("".join(map(str, adapter.arena.materialize(target)))) == expected

        def forbidden() -> None:
            pytest.fail("issued source action reached native acquisition")

        monkeypatch.setattr(carry, "_reflected_kernel", forbidden)
        ledger = adapter.ledger
        ledger.max_nodes = ledger.nodes
        ledger.max_cache_entries = ledger.entries
        before = (ledger.nodes, ledger.entries, ledger.peak_nodes, ledger.peak_entries)
        assert carry.try_native_source_suffix(adapter, ticks) == target
        if ticks == 512:
            assert carry.try_native_root_endpoint(adapter, ticks) == target
        assert (
            ledger.nodes,
            ledger.entries,
            ledger.peak_nodes,
            ledger.peak_entries,
        ) == before
        assert carry.try_native_source_suffix(adapter, ticks - 1) is None
        adapter.max_state_bits = 1
        assert carry.try_native_source_suffix(adapter, ticks) is None
        adapter.max_state_bits = 8192
        ledger.max_nodes = ledger.nodes - 1
        with pytest.raises(BlockContextBudgetExceeded):
            carry.try_native_source_suffix(adapter, ticks)
        ledger.max_nodes = ledger.nodes
        ledger.max_cache_entries = ledger.entries - 1
        with pytest.raises(BlockContextBudgetExceeded):
            carry.try_native_source_suffix(adapter, ticks)
        ledger.max_cache_entries = ledger.entries
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "0")
        assert carry.try_native_source_suffix(adapter, ticks) is None
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1")
        phase = action.phase_in
        try:
            object.__setattr__(action, "phase_in", (phase + 1) % 4)
            with pytest.raises(ValueError, match="not published"):
                carry.try_native_source_suffix(adapter, ticks)
        finally:
            object.__setattr__(action, "phase_in", phase)
        assert carry.try_native_source_suffix(adapter, ticks) == target
        seed = adapter.source.seed
        try:
            object.__setattr__(adapter.source, "seed", seed + 2)
            with pytest.raises(ValueError, match="source is foreign or malformed"):
                carry.try_native_source_suffix(adapter, ticks)
        finally:
            object.__setattr__(adapter.source, "seed", seed)
    with DoubleReverseTerm(
        75,
        ticks,
        max_steps=ticks,
        max_state_bits=8192,
        max_context_nodes=1_000_000,
        max_cache_entries=100_000,
    ) as other:
        assert carry.try_native_source_suffix(other.source_adapter, ticks) is None
