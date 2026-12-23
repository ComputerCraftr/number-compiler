"""Finite source seams agree with the literal H action for both families."""

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.temporal_cone import (
    CarrySpacetimePower,
    TemporalSquareScratchReservation,
)
from number_compiler.arithmetic.carry.reflected_h_power import padded_h_cell
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.owned_memo import LedgerReservation


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("span", (1, 2, 4, 8, 16))
@pytest.mark.parametrize("fringe", (((), ()), ((7, 3), (9, 0))))
def test_native_seam_interface_matches_literal(
    multiplier: int, span: int, fringe: tuple[tuple[int, ...], tuple[int, ...]]
) -> None:
    def action(left: int, right: int) -> int:
        return padded_h_cell(left, right, multiplier)

    def batch(word: bytes, steps: int) -> tuple[bytes, int, int]:
        row = list(word)
        for _ in range(steps):
            row = [action(row[i - 1], value) for i, value in enumerate(row)]
        return bytes(row), steps, 0

    def edges(left: bytes, right: bytes, steps: int) -> tuple[bytes, bytes]:
        a = list(left)
        b = list(right) + [0] * steps
        for _ in range(steps):
            a = [action(a[i - 1] if i else 0, value) for i, value in enumerate(a)]
            b = [action(b[i - 1] if i else 0, value) for i, value in enumerate(b)]
        return bytes(a), bytes(b[steps:])

    ledger = ResourceLedger()
    owner = ledger.register("native-periodic-test", "scratch")
    arena = LedgerSLPArena(ledger, "native-periodic-test", "grammar")
    prefix, suffix = fringe
    motif = (11, 64, 27)
    source = prefix + motif * 32 + suffix
    try:
        root = arena.concat_many(
            (
                arena.word(prefix),
                arena.repeat(arena.word(motif), 32),
                arena.word(suffix),
            )
        )
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            bank = CarrySpacetimePower(
                scratch,
                None,
                None,
                cell_action=action,
                ring_batch=batch,
                ring_edges=edges,
            )
            try:
                output = bank.advance_blocks_slp(arena, root, span)
                assert arena.materialize(output) == bank.advance_blocks(source, span)
            finally:
                bank.release_temporary_storage()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)


def test_native_ring_reuses_rotated_batch_without_python_probe() -> None:
    from number_compiler.arithmetic.automata.cyclic_word_power import (
        CyclicWordPower,
        rotate_ring,
    )

    def unexpected_step(word: tuple[int, ...]) -> tuple[int, ...]:
        raise AssertionError(word)

    def batch(word: bytes, steps: int) -> tuple[bytes, int, int]:
        assert word == bytes((1, 2, 3)) and steps == 128
        return word[2:] + word[:2], 1, 127

    power = CyclicWordPower(unexpected_step, batch=batch)
    try:
        assert rotate_ring(*power.power((1, 2, 3), 0, 7)) == (3, 1, 2)
        assert rotate_ring(*power.power((2, 3, 1), 0, 7)) == (1, 2, 3)
        assert power.native_batch_hits == power.hits == 1
        assert (power.native_steps, power.native_skipped) == (1, 127)
        assert power.local_cells == 3
    finally:
        power.close()


def test_lsd_cell_fold_preserves_zero_blocks_and_reclaims_children() -> None:
    from number_compiler.arithmetic.carry.reflected_h_integer import h_cell_integer

    ledger = ResourceLedger()
    owner = ledger.register("ring-number", "scratch")
    arena = LedgerSLPArena(ledger, "ring-number", "grammar")
    try:
        unit = arena.word((17, 0, 3, 0))
        copies = arena.repeat(unit, 513)
        root = arena.concat_many((unit, copies, arena.terminal(8)))
        expected = 8
        for _ in range(514):
            expected = expected * 100**4 + 30017
        assert h_cell_integer(arena, root, owner, 15000) == expected
        assert ledger.account_usage(owner) == (0, 0)
        with pytest.raises(ValueError, match="bit envelope"):
            h_cell_integer(arena, root, owner, 100)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
