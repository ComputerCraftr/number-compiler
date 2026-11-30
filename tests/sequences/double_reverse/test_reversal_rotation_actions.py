"""Rotation identities govern executing reversal actions, not only guards."""

from __future__ import annotations

import random

import pytest

from number_compiler.arithmetic.automata.cyclic_word_power import (
    CyclicWordPower,
    canonical_ring,
    rotate_ring,
)
from number_compiler.arithmetic.carry.reflected_h_power import padded_h_cell
from number_compiler.sequences.double_reverse.protected_temporal_bank import (
    advance_periodic_state,
)
from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell


@pytest.mark.parametrize("multiplier,motif", ((2, (14, 85)), (5, (15, 84))))
def test_certified_rotor_powers_without_horizon_sized_states(
    multiplier: int, motif: tuple[int, ...]
) -> None:
    def step(word: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(
            padded_h_cell(word[i - 1], x, multiplier) for i, x in enumerate(word)
        )

    bank = CyclicWordPower(step)
    assert step(motif) == motif[::-1]
    for depth in (0, 1, 8, 4096):
        for offset in range(2):
            result, phase = bank.power(motif, offset, depth)
            assert rotate_ring(result, phase) == rotate_ring(
                motif, offset + pow(2, depth, 2)
            )
    assert bank.misses == 1
    assert bank.local_cells == 2
    assert bank.closed_rotations > 0


@pytest.mark.parametrize("multiplier", (2, 5))
def test_ring_power_is_exact_and_rotation_reuses_action(multiplier: int) -> None:
    rng = random.Random(73)

    def step(word: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(
            padded_h_cell(word[i - 1], x, multiplier) for i, x in enumerate(word)
        )

    bank = CyclicWordPower(step)
    for _ in range(40):
        word = tuple(rng.randrange(100) for _ in range(rng.randint(1, 8)))
        depth = rng.randrange(7)
        expected = word
        for _ in range(1 << depth):
            expected = step(expected)
        result, phase = bank.power(word, 0, depth)
        assert rotate_ring(result, phase) * (len(word) // len(result)) == expected
        before = bank.misses
        shifted, phase = bank.power(rotate_ring(word, 3), 0, depth)
        assert shifted == result
        assert rotate_ring(shifted, phase) * (len(word) // len(shifted)) == rotate_ring(
            expected, 3
        )
        assert bank.misses == before


def test_protected_stencil_canonical_state_preserves_skew_and_frame() -> None:
    rng = random.Random(196)

    def step(word: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(
            stencil_cell(word[i - 1], x, word[(i + 1) % len(word)])
            for i, x in enumerate(word)
        )

    bank = CyclicWordPower(step)
    for _ in range(100):
        left = tuple(rng.randrange(10) for _ in range(rng.randint(1, 8)))
        right = tuple(rng.randrange(10) for _ in range(rng.randint(1, 8)))
        a, b = rng.randrange(len(left)), rng.randrange(len(right))
        phase = rng.randrange(4)
        raw = (left, right, a, b, phase)
        cl, ca = canonical_ring(left, a)
        cr, cb = canonical_ring(right, b)
        pointed = (cl, cr, ca, cb, phase)
        for _ in range(8):
            raw, expected = advance_periodic_state(raw)
            pointed, actual = advance_periodic_state(pointed, ring_power=bank)
            assert actual == expected
            assert pointed[:4] == (
                *canonical_ring(raw[0], raw[2])[:1],
                *canonical_ring(raw[1], raw[3])[:1],
                canonical_ring(raw[0], raw[2])[1],
                canonical_ring(raw[1], raw[3])[1],
            )


@pytest.mark.parametrize("multiplier,unit", ((2, 4158), (5, 5148)))
def test_periodic_source_publication_selects_executing_ring(
    multiplier: int, unit: int
) -> None:
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.arithmetic.carry.reflected_h_power import (
        padded_h_publish,
    )
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.resources.metric_keys import arithmetic_carry as keys

    seed = unit * ((10**8192 - 1) // 9999)
    ledger = ResourceLedger()
    owner = ledger.register("rotation-test", "scratch")
    arena = LedgerSLPArena(ledger, "rotation-out", "output")
    try:
        root = padded_h_publish(
            seed,
            129,
            multiplier,
            arena=arena,
            scratch_owner=owner,
            max_state_bits=40000,
            use_slp_power=True,
        )
        assert ledger.counters.get(keys.REFLECTED_H_CYCLIC_ACTION_MISSES, 0) > 0
        expected = padded_h_publish(
            seed,
            129,
            multiplier,
            arena=arena,
            scratch_owner=owner,
            max_state_bits=40000,
            use_slp_power=False,
        )
        assert arena.materialize(root) == arena.materialize(expected)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


def test_periodic_tile_cache_preserves_phase_and_hits_before_join_work() -> None:
    from number_compiler.arithmetic.automata.temporal_cone import (
        TemporalSquareScratchReservation,
    )
    from number_compiler.arithmetic.automata.temporal_cone_ring_tiles import (
        RingTileCoordinates,
    )
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.resources.owned_memo import LedgerReservation

    ledger = ResourceLedger()
    owner = ledger.register("periodic-seams", "scratch")
    calls: list[tuple[int, int]] = []
    pairs: dict[tuple[int, int], int] = {}

    def pair(left: int, right: int) -> int:
        calls.append((left, right))
        return pairs.setdefault((left, right), 100 + len(pairs))

    try:
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            power = CyclicWordPower(lambda word: word, scratch.acquire, scratch.release)
            tiles = RingTileCoordinates(scratch, power)
            tiles.enabled = True
            try:
                left = tiles.tile((3, 7), 0, 5, pair)
                calls.clear()
                assert tiles.tile((3, 7), 0, 5, pair) == left
                assert calls == []
                right = tiles.tile((3, 7), 1, 5, pair)
                assert right != left
            finally:
                tiles.close()
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("multiplier", (2, 5))
def test_closed_multistate_ring_uses_bounded_semantic_orbit(multiplier: int) -> None:
    def step(word: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(
            padded_h_cell(word[i - 1], digit, multiplier)
            for i, digit in enumerate(word)
        )

    orbit = [(1,)]
    while step(orbit[-1]) != orbit[0]:
        orbit.append(step(orbit[-1]))
        assert len(orbit) <= 64
    bank = CyclicWordPower(step)
    target, phase = bank.power((1,), 0, 4096)
    assert rotate_ring(target, phase) == orbit[pow(2, 4096, len(orbit))]
    assert len(orbit) == bank.misses == bank.local_cells == 30
