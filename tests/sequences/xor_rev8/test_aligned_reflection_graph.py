"""Cold octal reflection over shared wide grammar nodes."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.reflected_grammar import pair_reflected_word
from number_compiler.sequences.xor_rev8.spatial_rows import advance_spatial_word
from tests.sequences.xor_rev8.literal import xor_oct_step


def _check_reflection(
    multiplier: int, monkeypatch: pytest.MonkeyPatch, *, aligned: bool
) -> None:
    import number_compiler.sequences.xor_rev8.reflected_grammar as grammar

    ledger = ResourceLedger()
    scratch = ledger.register("octal-aligned-test-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-aligned-test", "test")
    action = OctalSpatialAction(arena, multiplier)
    try:
        a = arena.word((7, 2, 4, 5, 1, 3, 6, 4))
        b = arena.word((5, 6, 0, 2, 4, 3, 7, 1))
        for _ in range(8):
            a, b = arena.concat(a, b), arena.concat(b, a)

        def wrap(copies: int) -> int:
            repeated = arena.repeat(a, copies)
            if aligned:
                return repeated
            return arena.concat(
                arena.terminal(1), arena.concat(repeated, arena.word((5, 7)))
            )

        small = wrap(2 if aligned else 1)
        reference = int("".join(map(str, reversed(arena.materialize(small)))), 8)
        expected = tuple(
            map(int, format(xor_oct_step(reference, multiplier), "o")[::-1])
        )

        def forbid(*args: object, **kwargs: object) -> None:
            raise AssertionError("source reopened its flat motif extractor")

        monkeypatch.setattr(grammar, "_segments", forbid)
        monkeypatch.setattr(LedgerSLPArena, "materialize", forbid)
        result = advance_spatial_word(arena, action, small, scratch)
        assert arena.nodes[result].length == len(expected)
        assert all(
            symbol_at(arena, result, i) == digit for i, digit in enumerate(expected)
        )
        huge = wrap(1 << 4096)
        paired = pair_reflected_word(arena, huge, scratch)
        width = arena.nodes[huge].length
        assert arena.nodes[paired].length == width
        for index in (0, 1, 31, width // 2 - 1, width // 2, width - 1):
            assert symbol_at(arena, paired, index) == 8 * symbol_at(
                arena, huge, index
            ) + symbol_at(arena, huge, width - 1 - index)
        if aligned:
            huge_result = advance_spatial_word(arena, action, huge, scratch)
            assert arena.nodes[huge_result].length > 1 << 4096
            assert ledger.counters["xor_rev8_spatial_paired_columns"] <= 192
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 3, 93))
def test_wide_reflection_and_native_owner(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    _check_reflection(multiplier, monkeypatch, aligned=True)


@pytest.mark.parametrize("multiplier", (2, 3, 93))
def test_misaligned_shared_reflection_without_flat_segments(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    _check_reflection(multiplier, monkeypatch, aligned=False)
