"""Bounded native octal actions in the existing paired grammar owner."""

from __future__ import annotations

import random

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.resources.ledger import ResourceLedger
from tests.arithmetic.carry.test_octal_spatial_action import literal, octal_inlets


@pytest.mark.parametrize("mode", (2, 3, 93))
def test_word_actions_and_all_inlets(
    mode: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    rng = random.Random(196)
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-word-audit", "test")
    action = OctalSpatialAction(arena, mode)
    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    try:
        for width in (1, 2, 8, 13, 20):
            for sample in range(48):
                symbols = [rng.randrange(64) for _ in range(width)]
                if sample == 0:
                    symbols = [63] * width
                x = sum((s // 8) << (3 * i) for i, s in enumerate(symbols))
                y = sum((s % 8) << (3 * i) for i, s in enumerate(symbols))
                root = arena.word(symbols)
                for inlet, row in zip(
                    octal_inlets(mode),
                    native.octal_word_action(x, y, width, mode),
                    strict=True,
                ):
                    digits, carry, extent = literal(symbols, mode, inlet)
                    assert row == (
                        sum(d << (3 * i) for i, d in enumerate(digits)),
                        3 * carry[0] + carry[1] if mode == 93 else carry[0],
                        extent,
                    )
                    result = action.apply(root, inlet)
                    assert arena.materialize(result.root) == tuple(digits)
                    assert (result.carry, result.extent) == (carry, extent)
        assert ledger.counters["xor_rev8_spatial_word_actions"] > 0
        if mode == 93:
            root = arena.word(tuple(range(8)) * 2)
            other = arena.word(tuple(s + 8 for s in tuple(range(8)) * 2))
            expected = action.apply(root, (0, 0))
            before = ledger.counters.get("xor_rev8_spatial_word_hits", 0)
            assert action.apply(other, (0, 0)) == expected
            assert ledger.counters["xor_rev8_spatial_word_hits"] > before
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_word_admission_is_explicit_and_bounded(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    for width, mode in ((0, 2), (21, 2), (8, 4)):
        with pytest.raises(ValueError):
            native.octal_word_action(0, 0, width, mode)
    with pytest.raises(ValueError):
        native.octal_word_action(1 << 24, 0, 8, 2)
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-word-default", "test")
    action = OctalSpatialAction(arena, 2)
    monkeypatch.delenv("NUMBER_COMPILER_REV8_WORD_RAM", raising=False)
    try:
        action.apply(arena.word(tuple(range(8))), (0,))
        assert ledger.counters.get("xor_rev8_spatial_word_actions", 0) == 0
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0
