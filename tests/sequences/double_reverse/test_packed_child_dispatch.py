"""Packed child dispatch after an actual root-capacity refusal."""

from __future__ import annotations

import random

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.owned_memo import OwnedMemo
from number_compiler.sequences.double_reverse import temporal_carry_spacetime
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell


def _literal_cone(digits: tuple[int, ...]) -> tuple[int, ...]:
    for _ in range(128):
        digits = tuple(
            stencil_cell(*triple)
            for triple in zip(digits, digits[1:], digits[2:], strict=False)
        )
    return digits


@pytest.mark.parametrize(("capacity", "succeeds"), ((1300, False), (1350, True)))
def test_actual_root_refusal_tries_bounded_children(
    capacity: int, succeeds: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    digits = tuple(random.Random(59).choices(range(10), k=512))
    literal = _literal_cone(digits)
    calls: list[tuple[int, bool]] = []
    original = temporal_carry_spacetime.try_source_bound_square_cone

    def checked(arena: object, root: int, steps: int, owner: int) -> int | None:
        from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena

        assert isinstance(arena, LedgerSLPArena)
        result = original(arena, root, steps, owner)
        calls.append((steps, result is not None))
        return result

    monkeypatch.setattr(
        temporal_carry_spacetime, "try_source_bound_square_cone", checked
    )
    with DoubleReverseTerm(
        1, 1, max_context_nodes=capacity, max_cache_entries=2 * capacity
    ) as term:
        engine = term.temporal_engine
        source = engine.arena.word(digits)
        if succeeds:
            result = engine.cone_step_for_pointed_window(source, 128)
            assert engine.arena.materialize(result) == literal
            before = len(calls)
            assert engine.cone_step_for_pointed_window(source, 128) == result
            assert len(calls) == before
            assert calls[0] == (128, False)
            assert any(steps < 128 and hit for steps, hit in calls[1:])
        else:
            with pytest.raises(BlockContextBudgetExceeded):
                engine.cone_step_for_pointed_window(source, 128)
            assert calls[0] == (128, False)
    assert engine.ledger.nodes == engine.ledger.entries == 0


@pytest.mark.parametrize("failure", (KeyboardInterrupt, BlockContextBudgetExceeded))
def test_child_publication_failure_rolls_back_new_root(
    monkeypatch: pytest.MonkeyPatch,
    failure: type[BaseException],
) -> None:
    digits = tuple(random.Random(59).choices(range(10), k=512))
    original_try = temporal_carry_spacetime.try_source_bound_square_cone
    original_set = OwnedMemo[tuple[int, int], int].__setitem__
    checkpoints: list[int] = []
    with DoubleReverseTerm(
        1, 1, max_context_nodes=1350, max_cache_entries=2700
    ) as term:
        engine = term.temporal_engine
        source = engine.arena.word(digits)

        def track(arena: object, root: int, steps: int, owner: int) -> int | None:
            from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena

            assert isinstance(arena, LedgerSLPArena)
            checkpoint = len(arena.nodes)
            result = original_try(arena, root, steps, owner)
            if steps < 128 and result is not None:
                checkpoints.append(checkpoint)
            return result

        def reject(
            store: OwnedMemo[tuple[int, int], int], key: tuple[int, int], value: int
        ) -> None:
            if checkpoints and key[1] == 64:
                raise failure("packed child publication interrupted")
            original_set(store, key, value)

        with monkeypatch.context() as patch:
            patch.setattr(
                temporal_carry_spacetime, "try_source_bound_square_cone", track
            )
            patch.setattr(OwnedMemo, "__setitem__", reject)
            with pytest.raises(failure, match="packed child publication"):
                engine.cone_step_for_pointed_window(source, 128)
        assert checkpoints
        assert len(engine.arena.nodes) == checkpoints[-1]
        result = engine.cone_step_for_pointed_window(source, 128)
        assert engine.arena.materialize(result) == _literal_cone(digits)
    assert engine.ledger.nodes == engine.ledger.entries == 0
