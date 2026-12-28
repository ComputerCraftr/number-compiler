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


@pytest.mark.parametrize("walk_mode", ("off", "on", "blocked", "limit", "capped"))
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize(
    ("span", "repetitions"), ((1, 32), (2, 32), (4, 32), (8, 32), (16, 32), (64, 33))
)
@pytest.mark.parametrize("fringe", (((), ()), ((7, 3), (9, 0))))
def test_native_seam_interface_matches_literal(
    multiplier: int,
    span: int,
    repetitions: int,
    fringe: tuple[tuple[int, ...], tuple[int, ...]],
    walk_mode: str,
    monkeypatch: pytest.MonkeyPatch,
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

    if walk_mode == "off":
        monkeypatch.delenv(
            "NUMBER_COMPILER_EXPERIMENTAL_H_INTERVAL_WALK", raising=False
        )
    else:
        monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_H_INTERVAL_WALK", "1")
    if walk_mode == "limit":
        from number_compiler.arithmetic.automata import temporal_cone_periodic

        monkeypatch.setattr(temporal_cone_periodic, "MAX_H_SOURCE_WALK_FRONTIER", 1)
    if walk_mode == "blocked":
        original = TemporalSquareScratchReservation.try_acquire

        def deny_frontier(
            owner: TemporalSquareScratchReservation, entries: int, nodes: int
        ) -> bool:
            if entries == nodes == 64:
                return False
            return original(owner, entries, nodes)

        monkeypatch.setattr(
            TemporalSquareScratchReservation, "try_acquire", deny_frontier
        )

    ledger = (
        ResourceLedger(max_nodes=1_000_000, max_cache_entries=1_000_000)
        if walk_mode == "capped"
        else ResourceLedger()
    )
    owner = ledger.register("native-periodic-test", "scratch")
    arena = LedgerSLPArena(ledger, "native-periodic-test", "grammar")
    prefix, suffix = fringe
    motif = (11, 64, 27)
    source = prefix + motif * repetitions + suffix
    try:
        root = arena.concat_many(
            (
                arena.word(prefix),
                arena.repeat(arena.word(motif), repetitions),
                arena.word(suffix),
            )
        )
        source_reads: list[int] = []
        if walk_mode == "off":
            from number_compiler.arithmetic.automata import temporal_cone_periodic
            from number_compiler.arithmetic.automata.slp_walks import (
                symbol_at as original_symbol_at,
            )

            def observed_symbol_at(
                source_arena: LedgerSLPArena, node: int, index: int
            ) -> int:
                if source_arena is arena and node == root:
                    source_reads.append(index)
                return original_symbol_at(source_arena, node, index)

            monkeypatch.setattr(temporal_cone_periodic, "symbol_at", observed_symbol_at)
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
                counters = ledger.counters
                expected_digits = 2 * span + len(prefix) + len(suffix) + len(motif)
                overlap = max(0, 2 * span - len(motif) * repetitions)
                if walk_mode == "on":
                    assert (
                        counters["reflected_h_source_walk_digits"]
                        == expected_digits - overlap
                    )
                    assert (
                        0
                        < counters["reflected_h_source_walk_nodes"]
                        <= counters["reflected_h_source_walk_tasks"]
                        <= 8 * expected_digits + 256
                    )
                    assert not counters.get("reflected_h_source_walk_fallbacks")
                elif walk_mode in ("blocked", "limit", "capped"):
                    assert counters["reflected_h_source_walk_fallbacks"] == 1
                    assert (
                        counters["reflected_h_source_point_digits"]
                        == expected_digits - overlap
                    )
                    assert not counters.get("reflected_h_source_walk_digits")
                    if walk_mode == "limit":
                        assert counters["reflected_h_source_walk_tasks"] > 0
                else:
                    assert not counters.get("reflected_h_source_walk_tasks")
                    assert len(source_reads) == expected_digits - len(motif) - overlap
                    assert len(source_reads) == len(set(source_reads))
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


@pytest.mark.parametrize(
    ("multiplier", "motif", "alternate", "expected"),
    ((2, (14, 85), 51, (85, 83)), (5, (15, 84), 21, (84, 33))),
)
@pytest.mark.parametrize(("repeats", "divergence"), ((64, 129), (65, 131)))
def test_issued_rotor_phase_does_not_determine_later_fringe(
    multiplier: int,
    motif: tuple[int, int],
    alternate: int,
    expected: tuple[int, int],
    repeats: int,
    divergence: int,
) -> None:
    from collections.abc import Callable
    from typing import cast

    from number_compiler.arithmetic.carry import reflected_h_power
    from number_compiler.arithmetic.carry.reflected_h_periodic import (
        periodic_cell_parts,
    )
    from tests.support.private_attributes import private_test_attribute

    issue = cast(
        Callable[[tuple[int, ...], int, int], tuple[tuple[int, ...], int]],
        private_test_attribute(reflected_h_power, "_padded_h_inlet"),
    )
    rows: list[tuple[int, ...]] = []
    for first in (1, alternate):
        cells = (first,) + motif * repeats + (23,)
        decimal = "".join(str(cell % 10) + str(cell // 10) for cell in cells)
        seed = int(decimal)
        digits = tuple(int(digit) for digit in reversed(str(seed)))
        row, horizon = issue(digits, 2 * divergence + 1, multiplier)
        assert row == cells and horizon == divergence
        assert periodic_cell_parts(row) == (1, 1, 2)
        rows.append(row)
    for tick in range(1, divergence + 1):
        rows = [
            tuple(
                padded_h_cell(row[i - 1] if i else 0, value, multiplier)
                for i, value in enumerate(row)
            )
            for row in rows
        ]
        edge = (rows[0][-1], rows[1][-1])
        if tick == divergence:
            assert edge == expected
        else:
            assert edge[0] == edge[1]
