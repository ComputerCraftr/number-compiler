"""Source-bound rotor splice retains both exact finite fringes."""

from typing import NoReturn

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.temporal_cone import (
    CarrySpacetimePower,
    TemporalSquareScratchReservation,
)
from number_compiler.arithmetic.carry.reflected_h_power import padded_h_cell
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.owned_memo import LedgerReservation


def _sweep(row: tuple[int, ...], span: int, multiplier: int) -> tuple[int, ...]:
    for _ in range(span):
        row = tuple(
            padded_h_cell(row[index - 1] if index else 0, value, multiplier)
            for index, value in enumerate(row)
        )
    return row


@pytest.mark.parametrize("multiplier,motif", [(2, (14, 85)), (5, (15, 84))])
def test_single_rotor_splice_keeps_both_fringe_outputs(
    multiplier: int, motif: tuple[int, int]
) -> None:
    span = 128
    calls: list[int] = []

    def pair(left: int, right: int) -> int:
        return padded_h_cell(left, right, multiplier)

    def unexpected(*_args: object) -> NoReturn:
        pytest.fail("separate periodic native call")

    def splice(left: bytes, right: bytes, word: bytes, steps: int) -> object:
        calls.append(steps)
        assert tuple(word) == motif and steps == span
        left_out = _sweep(tuple(left), steps, multiplier)
        right_out = _sweep(tuple(right) + (0,) * steps, steps, multiplier)[steps:]
        visits = steps * (len(left) + len(right)) + steps * (steps + 1) // 2
        return (
            bytes(left_out),
            bytes(right_out),
            word,
            1,
            steps - 1,
            8,
            steps,
            visits,
            4,
        )

    ledger = ResourceLedger()
    owner = ledger.register("rotor-test", "scratch")
    arena = LedgerSLPArena(ledger, "rotor-test", "grammar")
    source = motif * 300
    try:
        root = arena.repeat(arena.word(motif), 300)
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch,
                None,
                None,
                cell_action=pair,
                ring_batch=unexpected,
                ring_edges=unexpected,
                ring_rotor=splice,
            )
            try:
                output = bank.advance_blocks_slp(arena, root, span)
                assert arena.materialize(output) == _sweep(
                    source + (0,) * span, span, multiplier
                )
                stats = bank.stats
                assert calls == [128]
                assert stats.cyclic_rotor_splices == 1
                assert stats.cyclic_rotor_compositions == 8
                assert (
                    stats.cyclic_native_steps == 1
                    and stats.cyclic_native_skipped == 127
                )
                assert stats.cyclic_rotor_edge_cells == 41024
                assert stats.cyclic_rotor_source_cells == 258
                assert stats.cyclic_rotor_stack_array_bytes == 8288
                assert stats.cyclic_rotor_witness_comparisons == 8
            finally:
                bank.release_temporary_storage()
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("compositions,comparisons", [(7, 4), (8, 3), (8, 5)])
def test_rotor_rejects_inexact_accounting(compositions: int, comparisons: int) -> None:
    def splice(left: bytes, right: bytes, word: bytes, span: int) -> object:
        visits = span * (len(left) + len(right)) + span * (span + 1) // 2
        return left, right, word, 1, span - 1, compositions, span, visits, comparisons

    def unexpected(*_args: object) -> NoReturn:
        pytest.fail("separate periodic native call")

    ledger = ResourceLedger()
    owner = ledger.register("rotor-invalid", "scratch")
    arena = LedgerSLPArena(ledger, "rotor-invalid", "grammar")
    try:
        root = arena.repeat(arena.word((14, 85)), 300)
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch,
                None,
                None,
                cell_action=lambda left, right: padded_h_cell(left, right, 2),
                ring_batch=unexpected,
                ring_edges=unexpected,
                ring_rotor=splice,
            )
            try:
                with pytest.raises(ValueError, match="accounting"):
                    bank.advance_blocks_slp(arena, root, 128)
                assert bank.stats.cyclic_rotor_splices == 0
            finally:
                bank.release_temporary_storage()
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
