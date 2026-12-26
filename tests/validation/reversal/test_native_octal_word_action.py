"""Bounded native octal actions in the existing paired grammar owner."""

from __future__ import annotations

import random
from collections.abc import Callable
from typing import cast

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.resources.ledger import ResourceLedger
from tests.arithmetic.carry.test_octal_spatial_action import literal, octal_inlets


@pytest.mark.parametrize("mode", (2, 3))
@pytest.mark.parametrize("width", (1, 8, 20))
def test_single_native_word_matches_all_inlet_owner(mode: int, width: int) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    if not hasattr(native, "octal_word_selected_action"):
        pytest.skip("single-inlet native entry is unavailable")
    source = sum(((3 * index + 1) % 8) << (3 * index) for index in range(width))
    reflected = sum(((5 * index + 2) % 8) << (3 * index) for index in range(width))
    rows = native.octal_word_action(source, reflected, width, mode)
    for inlet, expected in enumerate(rows):
        assert (
            native.octal_word_selected_action(source, reflected, width, mode, inlet)
            == expected
        )
    for fields in (
        (True, 0, width, mode, 0),
        (-1, 0, width, mode, 0),
        (0, 0, width, mode, 1 << 80),
        (0, 0, 21, mode, 0),
        (0, 0, width, 93, 0),
        (0, 0, width, mode, mode),
    ):
        with pytest.raises((TypeError, ValueError, OverflowError)):
            native.octal_word_selected_action(*fields)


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


@pytest.mark.parametrize(
    ("mode", "source"),
    (
        (2, "1235027022644703"),
        (2, "4114012637152715"),
        (2, "7544141053046173"),
        (3, "2701152447664021"),
        (3, "6746022417023205"),
        (3, "2121310135124270"),
    ),
)
def test_native_word_runs_through_physical_row_owner(
    mode: int, source: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The physical row owner preserves carries, extent and source binding."""
    import number_compiler.arithmetic.carry.octal_spatial_action as octal_actions
    import number_compiler.sequences.xor_rev8.spatial_rows as spatial_rows
    from tests.sequences.xor_rev8.literal import xor_oct_step

    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    kernel = cast(
        Callable[[int, int, int, int], tuple[tuple[int, int, int], ...]],
        native.octal_word_action,
    )
    calls: list[tuple[int, int, int, int]] = []

    def checked_kernel(
        source_word: int, reflected: int, width: int, multiplier: int
    ) -> tuple[tuple[int, int, int], ...]:
        rows = kernel(source_word, reflected, width, multiplier)
        symbols = tuple(
            8 * ((source_word >> (3 * index)) & 7) + ((reflected >> (3 * index)) & 7)
            for index in range(width)
        )
        for inlet, row in zip(octal_inlets(multiplier), rows, strict=True):
            digits, carry, extent = literal(symbols, multiplier, inlet)
            assert row == (
                sum(digit << (3 * index) for index, digit in enumerate(digits)),
                carry[0],
                extent,
            )
        calls.append((source_word, reflected, width, multiplier))
        return rows

    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    monkeypatch.setattr(octal_actions, "octal_word_kernel", lambda: checked_kernel)
    ledger = ResourceLedger()
    scratch = ledger.register("native-octal-physical-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "native-octal-physical", "test")
    action = OctalSpatialAction(arena, mode)
    value = int(source, 8)
    root = arena.word(tuple(map(int, source[::-1])))
    try:
        successor = spatial_rows.advance_spatial_word(arena, action, root, scratch)
        expected = xor_oct_step(value, mode)
        assert arena.materialize(successor) == tuple(
            map(int, format(expected, "o")[::-1])
        )
        assert calls and ledger.counters["xor_rev8_spatial_word_actions"] > 0
        before_calls = len(calls)
        before_leaves = ledger.counters.get("xor_rev8_spatial_leaf_actions", 0)

        def forbidden(*_args: object, **_kwargs: object) -> None:
            raise AssertionError("a retained physical action reopened its source")

        with monkeypatch.context() as hit:
            hit.setattr(spatial_rows, "pair_reflected_word", forbidden)
            hit.setattr(octal_actions, "_schedule_children", forbidden)
            assert (
                spatial_rows.advance_spatial_word(arena, action, root, scratch)
                == successor
            )
        assert len(calls) == before_calls
        assert ledger.counters.get("xor_rev8_spatial_leaf_actions", 0) == before_leaves
        assert ledger.counters["xor_rev8_spatial_physical_action_hits"] == 1

        changed = value ^ 1
        changed_root = arena.word(tuple(map(int, format(changed, "o")[::-1])))
        changed_successor = spatial_rows.advance_spatial_word(
            arena, action, changed_root, scratch
        )
        assert arena.materialize(changed_successor) == tuple(
            map(int, format(xor_oct_step(changed, mode), "o")[::-1])
        )
        assert len(calls) > before_calls
        last_calls = len(calls)
        action.multiplier = 5 - mode
        with pytest.raises(RuntimeError, match="lost its source binding"):
            spatial_rows.advance_spatial_word(arena, action, root, scratch)
        assert len(calls) == last_calls
        action.multiplier = mode
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("width", (2, 8, 20))
def test_native_sparse_inlets_propagate_through_sevens_and_extent(width: int) -> None:
    """A one-bit inlet can alter every output digit and the final carry."""
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    mask = (1 << (3 * width)) - 1
    reflected = mask // 3
    assert 3 * reflected == mask
    rows = native.octal_word_action(mask, reflected, width, 3)
    assert rows[0] == (0, 0, 0)
    assert rows[1] == (mask, 1, width)
    assert rows[2] == (mask - 1, 1, width)
    symbols = tuple(
        8 * ((mask >> (3 * index)) & 7) + ((reflected >> (3 * index)) & 7)
        for index in range(width)
    )
    for inlet, row in zip(
        octal_inlets(93),
        native.octal_word_action(mask, reflected, width, 93),
        strict=True,
    ):
        digits, carry, extent = literal(symbols, 93, inlet)
        assert row == (
            sum(digit << (3 * index) for index, digit in enumerate(digits)),
            3 * carry[0] + carry[1],
            extent,
        )
