"""Exercise the same spatial rows on finite and compressed octal sources."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler import NumberCompiler, Xor2Rev8TermQuery, Xor3Rev8TermQuery
from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.spatial_rows import (
    SpatialOctalWord,
    advance_spatial_word,
)
from number_compiler.sequences.xor_rev8.term import XorRev8Term
from tests.sequences.xor_rev8.literal import xor_oct_step

_LOW = "701234567"
_MOTIF = "76525243"
_HIGH = "525217257"


@pytest.mark.parametrize("multiplier", (2, 3, 93))
def test_eight_compressed_physical_rows_preserve_both_charts(
    multiplier: int,
) -> None:
    copies = 1 << 128
    ledger = ResourceLedger()
    scratch = ledger.register("octal-test-spatial-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-test", "test")
    action = OctalSpatialAction(arena, multiplier)
    root = arena.concat_many(
        (
            arena.word(tuple(map(int, _LOW))),
            arena.repeat(arena.word(tuple(map(int, _MOTIF))), copies),
            arena.word(tuple(map(int, _HIGH))),
        )
    )
    short_copies = 64
    short = int((_LOW + _MOTIF * short_copies + _HIGH)[::-1], 8)
    extra_width = (copies - short_copies) * len(_MOTIF)
    try:
        for _ in range(8):
            root = advance_spatial_word(arena, action, root, scratch)
            short = xor_oct_step(short, multiplier)
            reference = format(short, "o")[::-1]
            spatial = SpatialOctalWord(arena, action, root, scratch)
            width = arena.nodes[root].length
            assert width == len(reference) + extra_width
            assert spatial.band(0, 40) == tuple(map(int, reference[:40]))
            assert spatial.band(width - 40, 40) == tuple(map(int, reference[-40:]))
            assert spatial.band((1 << 96) + 160, 24) == tuple(
                map(int, reference[160:184])
            )
        assert ledger.counters["xor_rev8_spatial_paired_columns"] < 2048
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    ("query_type", "multiplier"), ((Xor2Rev8TermQuery, 2), (Xor3Rev8TermQuery, 3))
)
def test_public_cut_reuses_spatial_rows_without_an_integer_endpoint(
    query_type: type[Xor2Rev8TermQuery] | type[Xor3Rev8TermQuery],
    multiplier: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = int((_LOW + _MOTIF * 96 + _HIGH)[::-1], 8)
    value = seed
    for _ in range(8):
        value = xor_oct_step(value, multiplier)
    reference = format(value, "o")[::-1]

    def forbidden(*args: object, **kwargs: object) -> Never:
        pytest.fail("octal spatial cut built a whole integer endpoint")

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL", "1")
    monkeypatch.setattr(XorRev8Term, "_literal", forbidden)
    monkeypatch.setattr(SpatialOctalWord, "value", forbidden)
    term = NumberCompiler(shared_cache=False).project(query_type(8, seed=seed))
    assert term.read_digit_band(212, 24) == tuple(map(int, reference[212:236]))
    assert term.read_digit_band(215, 15) == tuple(map(int, reference[215:230]))
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.xor_rev8_work or ())
    assert work["spatial_physical_rows"] == 8
    assert work["spatial_paired_columns"] < len(reference)
    assert work["spatial_band_digits"] == 39


def test_spatial_carry_memo_is_bound_to_its_multiplier() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-binding-test", "test")
    action = OctalSpatialAction(arena, 2)
    try:
        root = arena.word((7, 12))
        exact = action.apply(root)
        action.multiplier = 3
        with pytest.raises(RuntimeError, match="lost its source binding"):
            action.apply(root)
        action.multiplier = 2
        assert action.apply(root) == exact
    finally:
        action.dispose()
        arena.dispose()


@pytest.mark.parametrize(
    ("multiplier", "start", "first", "second"),
    (
        (2, "1060", "462", "132"),
        (2, "1270", "432", "42"),
        (3, "1013", "10310", None),
        (3, "1023", "10620", None),
    ),
)
def test_width_birth_and_zero_trim_keep_physical_reflection_origin(
    multiplier: int, start: str, first: str, second: str | None
) -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("octal-trim-test", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-trim-test", "test")
    action = OctalSpatialAction(arena, multiplier)
    try:
        root = arena.word(tuple(map(int, start[::-1])))
        root = advance_spatial_word(arena, action, root, scratch)
        assert "".join(map(str, arena.materialize(root)))[::-1] == first
        root = advance_spatial_word(arena, action, root, scratch)
        expected = format(xor_oct_step(int(first, 8), multiplier), "o")
        assert "".join(map(str, arena.materialize(root)))[::-1] == expected
        if second is not None:
            assert expected == second
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 3))
def test_constant_pair_action_contracts_before_opening_child(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-constant-test", "test")
    action = OctalSpatialAction(arena, multiplier)
    try:
        length = 10**120
        root = arena.repeat(arena.terminal(8 * 3 + 0), length)

        def forbidden(*args: object, **kwargs: object) -> Never:
            pytest.fail("constant action opened its child")

        monkeypatch.setattr(action, "_terminal", forbidden)
        for inlet in range(multiplier):
            result = action.apply(root, (inlet,))
            assert result.carry == (0,)
            assert arena.nodes[result.root].length == length
            assert result.extent == length
            assert arena.nodes[result.root].kind in ("CONCAT", "REPEAT")
        assert ledger.counters["xor_rev8_spatial_constant_run_actions"] == 1
        assert (
            ledger.counters["xor_rev8_spatial_constant_run_carry_evaluations"]
            <= 4 * multiplier
        )
        assert ledger.counters.get("xor_rev8_spatial_leaf_actions", 0) == 0
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0
