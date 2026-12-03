"""Independent signed moments of issued, normalized octal output bands."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.spatial_hermite import spatial_hermite
from number_compiler.sequences.xor_rev8.spatial_rows import (
    SpatialOctalWord,
    advance_spatial_word,
)
from tests.sequences.xor_rev8.literal import xor_oct_step


def _literal_jet(digits: tuple[int, ...]) -> tuple[int, int]:
    value = sum((-1) ** i * digit for i, digit in enumerate(digits))
    derivative = sum(i * (-1) ** (i - 1) * digit for i, digit in enumerate(digits) if i)
    return value % 16, derivative % 16


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize("start,count", ((0, 1), (0, 17), (2, 9), (63, 65), (310, 12)))
def test_hermite_reads_exact_physical_rows_and_clips(
    multiplier: int, start: int, count: int
) -> None:
    low = "701234567"
    motif = "76525243"
    high = "525217257"
    seed = int((low + motif * 32 + high)[::-1], 8)
    ledger = ResourceLedger()
    scratch = ledger.register("octal-jet-test", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-jet-test", "test")
    action = OctalSpatialAction(arena, multiplier)
    root = arena.concat_many(
        (
            arena.word(tuple(map(int, low))),
            arena.repeat(arena.word(tuple(map(int, motif))), 32),
            arena.word(tuple(map(int, high))),
        )
    )
    try:
        value = seed
        for _ in range(4):
            root = advance_spatial_word(arena, action, root, scratch)
            value = xor_oct_step(value, multiplier)
            width = arena.nodes[root].length
            word = SpatialOctalWord(arena, action, root, scratch)
            digits = tuple((value >> (3 * i)) & 7 for i in range(start, start + count))
            assert spatial_hermite(word, start, count) == _literal_jet(digits)
            assert width == len(format(value, "o"))
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_hermite_powers_a_repeat_without_reading_a_single_digit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("octal-jet-test", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-jet-test", "test")
    action = OctalSpatialAction(arena, 2)
    root = arena.repeat(arena.terminal(7), 10**120)
    word = SpatialOctalWord(arena, action, root, scratch)

    def forbidden(*args: object, **kwargs: object) -> Never:
        pytest.fail("Hermite repeat expanded the physical output band")

    monkeypatch.setattr(SpatialOctalWord, "band", forbidden)
    try:
        assert spatial_hermite(word, 10**110 + 17, 4096) == _literal_jet((7,) * 4096)
        assert ledger.counters["xor_rev8_spatial_hermite_powered_repeats"] > 0
        assert ledger.counters["xor_rev8_spatial_hermite_summary_nodes"] == 1
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_hermite_reservation_refusal_releases_transient_work() -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("octal-jet-test", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-jet-test", "test")
    action = OctalSpatialAction(arena, 2)
    root = arena.repeat(arena.terminal(7), 200)
    word = SpatialOctalWord(arena, action, root, scratch)
    initial = ledger.nodes
    ledger.tighten_limits(max_nodes=initial + 10, max_cache_entries=None)
    try:
        with pytest.raises(BlockContextBudgetExceeded):
            spatial_hermite(word, 1, 30)
        assert ledger.nodes == initial
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0
