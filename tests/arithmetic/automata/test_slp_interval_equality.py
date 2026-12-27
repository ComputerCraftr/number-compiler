"""Exact bounded ordered comparison across independent SLP shapes."""

import pytest

from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.automata.slp_interval import equal_padded_slp_intervals
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded


def test_interval_equality_checks_shape_padding_and_actual_work() -> None:
    arena = SLPArena()
    left = arena.word((1, 2, 1, 2))
    right = arena.repeat(arena.word((1, 2)), 2)
    different = arena.word((1, 2, 1, 3))
    calls = 0

    def charged() -> None:
        nonlocal calls
        calls += 1

    assert equal_padded_slp_intervals(
        arena, left, right, -2, -2, 8, max_work=1000, on_work=charged
    )
    assert calls > 0
    assert not equal_padded_slp_intervals(
        arena, left, different, 0, 0, 4, max_work=1000
    )
    assert not equal_padded_slp_intervals(arena, left, right, -1, 0, 4, max_work=1000)
    calls = 0
    with pytest.raises(BlockContextBudgetExceeded):
        equal_padded_slp_intervals(
            arena, left, right, 0, 0, 4, max_work=1, on_work=charged
        )
    assert calls == 1
