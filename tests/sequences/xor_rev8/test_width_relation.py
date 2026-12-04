"""Carry/zero witnesses for source-bound octal XOR width queries."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.spatial_rows import advance_spatial_word
from number_compiler.sequences.xor_rev8.width_relation import (
    ZeroRelation,
    octal_cell_relation,
    physical_next_width,
)
from tests.sequences.xor_rev8.literal import xor_oct_step


def test_ordered_carry_relation_composition_matches_literal() -> None:
    # Exhaust all finite carry maps, zero sets, and legal shared inlets.
    maps = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    for left_map in maps:
        for right_map in maps:
            for lz in range(8):
                for rz in range(8):
                    left, right = (
                        ZeroRelation(left_map, lz),
                        ZeroRelation(right_map, rz),
                    )
                    result = left.then(right)
                    for carry in range(3):
                        assert result.exits[carry] == right_map[left_map[carry]]
                        assert bool(result.zero_mask & (1 << carry)) == (
                            bool(lz & (1 << carry))
                            and bool(rz & (1 << left_map[carry]))
                        )


def test_twenty_nine_reachable_relations_include_identity() -> None:
    found = {ZeroRelation((0, 1, 2), 7)}
    found.update(octal_cell_relation(symbol) for symbol in range(64))
    while True:
        enlarged = found | {left.then(right) for left in found for right in found}
        if enlarged == found:
            break
        found = enlarged
    assert len(found) == 29


@pytest.mark.parametrize("word", ("0", "3", "7", "10", "122353", "6512" * 40))
def test_source_width_and_head_match_literal(word: str) -> None:
    source = int(word, 8)
    result = xor_oct_step(source, 3)
    ledger = ResourceLedger()
    scratch = ledger.register("width-test", "temporary_work")
    arena = LedgerSLPArena(ledger, "width-test", "test")
    try:
        root = arena.word(tuple(map(int, word[::-1])))
        width, head = physical_next_width(arena, root, scratch)
        literal = format(result, "o")
        assert (width, head) == (len(literal), int(literal[0]))
        assert ledger.counters["xor_rev8_width_relation_nodes"] > 0
    finally:
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_zero_word_with_one_hidden_mutation() -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("width-test", "temporary_work")
    arena = LedgerSLPArena(ledger, "width-test", "test")
    try:
        pattern = arena.word((2, 1, 5, 6))
        copies = 256
        root = arena.repeat(pattern, copies)
        value = int("6512" * copies, 8)
        width, head = physical_next_width(arena, root, scratch)
        expected = format(xor_oct_step(value, 3), "o")
        assert (width, head) == (len(expected), int(expected[0]))
        before = arena.word((2, 1, 5, 6) * 128)
        mutated = arena.word((2, 1, 4, 6))
        after = arena.word((2, 1, 5, 6) * 127)
        changed = arena.concat_many((before, mutated, after))
        changed_text = ("6512" * 127) + "6412" + ("6512" * 128)
        expected = format(xor_oct_step(int(changed_text, 8), 3), "o")
        assert physical_next_width(arena, changed, scratch) == (
            len(expected),
            int(expected[0]),
        )
    finally:
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_source_zero_action_precedes_output_expansion(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("width-test", "temporary_work")
    arena = LedgerSLPArena(ledger, "width-test", "test")
    action = OctalSpatialAction(arena, 3)
    try:
        root = arena.repeat(arena.word((2, 1, 5, 6)), 1 << 20)

        def forbidden(*args: object, **kwargs: object) -> None:
            pytest.fail("admitted zero output opened its physical row")

        monkeypatch.setattr(action, "apply", forbidden)
        next_root = advance_spatial_word(arena, action, root, scratch)
        assert arena.nodes[next_root].symbol == 0
        assert ledger.counters["xor_rev8_width_zero_hits"] == 1
        assert ledger.counters["xor_rev8_width_relation_nodes"] < 20
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0
