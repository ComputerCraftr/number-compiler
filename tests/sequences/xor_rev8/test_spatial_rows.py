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

_LOW = "701234567"
_MOTIF = "76525243"
_HIGH = "525217257"


def _step(value: int, multiplier: int) -> int:
    reflection = int(format(value, "o")[::-1], 8)
    if multiplier == 93:
        return (9 * reflection) ^ (3 * reflection)
    return value ^ (multiplier * reflection)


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
            short = _step(short, multiplier)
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
        value = _step(value, multiplier)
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
