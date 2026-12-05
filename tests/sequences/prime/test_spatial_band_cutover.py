"""Exact whole-band execution gates on the production prime action owner."""

from __future__ import annotations

from math import gcd, prod
from random import Random
from typing import Never

import pytest

from number_compiler.hashlife.execution.source_image_inventory import SourceImageDemand
from number_compiler.hashlife.execution.tile_scheduler import TileScheduler
from number_compiler.resources.metric_keys import prime as keys
from number_compiler.sequences.prime.coprime_rank import CoprimeRankDAG
from number_compiler.sequences.prime.ordered_rank import fixed_wheel_rank
from number_compiler.sequences.prime.successor_action import PrimeSuccessorActionArena
from number_compiler.sequences.prime.successor_action_contracts import (
    PrimeSuccessorPortEffect,
    PrimeSuccessorSource,
)
from number_compiler.sequences.prime.successor_image_adapter import (
    PrimeSuccessorImageAdapter,
)

_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def _forbid(*args: object, **kwargs: object) -> Never:
    raise AssertionError("an admitted whole band opened an arithmetic child")


def _direct(
    start: int, width: int, W: int, q: int, phase: int, forbidden: tuple[int, ...]
) -> tuple[int, int, tuple[int, ...]]:
    parent = deleted = 0
    offsets: list[int] = []
    for i in range(1, width + 1):
        if gcd(start + i, W) != 1:
            continue
        parent += 1
        if (i + phase) % q in forbidden:
            deleted += 1
        else:
            offsets.append(i - 1)
    return parent, deleted, tuple(offsets)


@pytest.mark.parametrize("depth", range(6))
def test_fixed_band_adjoint_all_inlets_and_selection(
    depth: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    # The fresh factor is explicitly admitted by the same owner, not supplied
    # as an unchecked primality oracle.  Poison the old rank and leaf paths
    # only after the descriptor has been authenticated.
    factors = _PRIMES[: depth + 1]
    W, q = prod(factors[:-1]), factors[-1]
    dag = CoprimeRankDAG(factors)
    forbidden = (0, q - 1) if q > 2 else (0,)
    arena = PrimeSuccessorActionArena(
        dag, q, parent_depth=depth, forbidden_residues=forbidden
    )
    scheduler = TileScheduler.source_only(dag.ledger)
    adapter = PrimeSuccessorImageAdapter(arena)
    scheduler.register_source_image_adapter(adapter)
    try:
        monkeypatch.setattr(dag, "count", _forbid)
        monkeypatch.setattr(dag, "count_progression_interval", _forbid)
        monkeypatch.setattr(arena, "_base_effect", _forbid)
        rng = Random(20261130 + depth)
        for _ in range(80):
            start = rng.randrange(3 * W + 1) + (10**30 * W * q if _ % 2 else 0)
            width = rng.randrange(400)
            phase = rng.randrange(q)
            parent, deleted, offsets = _direct(start, width, W, q, phase, forbidden)
            assert arena.interval_effect(
                start, width, phase
            ) == PrimeSuccessorPortEffect(
                phase, (phase + width) % q, parent, deleted, len(offsets)
            )
            action = arena.prefix(width)
            parent, deleted, offsets = _direct(0, width, W, q, phase, forbidden)
            assert arena.port_effect(action, phase).surviving_values == len(offsets)
            stop = rng.randrange(width + 1)
            assert arena.rank_before(action, phase, stop) == sum(
                i < stop for i in offsets
            )
            if offsets:
                k = rng.randrange(len(offsets))
                assert arena.select(action, phase, k) == offsets[k]
        width = W * q * (1 << 100) + 21
        action = arena.prefix(width)
        phase = q - 1
        source = PrimeSuccessorSource(arena.descriptor_id, phase)
        monkeypatch.setattr(adapter, "apply_primitive", _forbid)
        image = scheduler.source_image(adapter, source, action)
        mass = prod(p - 1 for p in factors[:-1]) * (q - len(forbidden))
        residual = _direct(0, 21, W, q, phase, forbidden)[2]
        expected = (1 << 100) * mass + len(residual)
        assert (
            scheduler.source_projection(
                adapter, image, SourceImageDemand("rank-before", (width,))
            ).value
            == expected
        )
        assert dag.ledger.counters.get("source_image_primitive_applications", 0) == 0
        assert dag.ledger.counters[keys.PRIME_SPATIAL_BAND_APPLICATIONS] == 1
        # The entire scheduler-owned action, not just an endpoint number, is
        # reusable. Warm application cannot even enter the interval evaluator.
        monkeypatch.setattr(arena, "interval_effect", _forbid)
        assert scheduler.source_image(adapter, source, action) == image
        assert dag.ledger.counters["source_image_application_hits"] == 1
        assert dag.pending_frames == 0
    finally:
        scheduler.dispose_source_images()
        arena.close()
        dag.close()
    assert dag.ledger.entries == dag.ledger.nodes == 0


def test_full_crt_band_at_deep_prefix_has_no_child_rank_or_port(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    factors = _PRIMES[:-1]
    q = _PRIMES[-1]
    dag = CoprimeRankDAG(factors)
    arena = PrimeSuccessorActionArena(dag, q, forbidden_residues=(0, 4, 17))
    adapter = PrimeSuccessorImageAdapter(arena)
    scheduler = TileScheduler.source_only(dag.ledger)
    scheduler.register_source_image_adapter(adapter)
    try:
        W = prod(factors)
        phi = prod(p - 1 for p in factors)
        copies = (1 << 150) + 127
        width = W * q * copies
        action = arena.power(q * copies)
        phase = 29
        source = PrimeSuccessorSource(arena.descriptor_id, phase)
        for obj, name in (
            (dag, "count"),
            (dag, "count_progression_interval"),
            (arena, "_base_effect"),
            (adapter, "apply_primitive"),
        ):
            monkeypatch.setattr(obj, name, _forbid)
        effect = PrimeSuccessorPortEffect(
            phase, phase, copies * q * phi, copies * 3 * phi, copies * (q - 3) * phi
        )
        assert arena.interval_effect(10**120 + 17, width, phase) == effect
        assert arena.port_effect(action, phase) == effect
        assert arena.rank_before(action, phase, W * q * (copies - 1)) == (
            (copies - 1) * (q - 3) * phi
        )
        image = scheduler.source_image(adapter, source, action)
        assert (
            scheduler.source_projection(
                adapter, image, SourceImageDemand("effect")
            ).value
            == effect
        )
        assert dag.ledger.counters.get("source_image_primitive_applications", 0) == 0
        assert dag.ledger.counters[keys.PRIME_SPATIAL_BAND_APPLICATIONS] == 1
        assert arena.metrics().action_nodes < 200
        assert arena.metrics().demanded_ports == 1
    finally:
        scheduler.dispose_source_images()
        arena.close()
        dag.close()
    assert dag.ledger.entries == dag.ledger.nodes == 0


def test_deep_macro_charges_only_its_unresolved_residual(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    factors, q = _PRIMES[:-1], _PRIMES[-1]
    W = prod(factors)
    P = W * q
    copies = 10**30
    phase = 9
    start = 10**50 * P + 127
    width = copies * P + 251
    forbidden = (0, 3, 11)
    dag = CoprimeRankDAG(factors)
    arena = PrimeSuccessorActionArena(dag, q, forbidden_residues=forbidden)
    try:
        count, progression = dag.count, dag.count_progression_interval

        # The unresolved fringe may use the exact rank DAG, but never with the
        # astronomical absolute extent.  This is a true moving-cut reduction.
        def bounded_count(limit: int, depth: int | None = None) -> int:
            assert 0 <= limit < 2 * P
            return count(limit, depth)

        def bounded_progression(
            lo: int, hi: int, modulus: int, residue: int, depth: int | None = None
        ) -> int:
            assert 0 <= lo <= hi < 2 * P
            return progression(lo, hi, modulus, residue, depth)

        monkeypatch.setattr(dag, "count", bounded_count)
        monkeypatch.setattr(dag, "count_progression_interval", bounded_progression)
        rp, rd, offsets = _direct(start, 251, W, q, phase, forbidden)
        phi = prod(p - 1 for p in factors)
        got = arena.interval_effect(start, width, phase)
        assert got == PrimeSuccessorPortEffect(
            phase,
            (phase + 251) % q,
            copies * q * phi + rp,
            copies * 3 * phi + rd,
            copies * (q - 3) * phi + len(offsets),
        )
        assert dag.ledger.counters[keys.PRIME_SPATIAL_RESIDUAL_PROJECTIONS] == 1
    finally:
        arena.close()
        dag.close()
    assert dag.ledger.entries == dag.ledger.nodes == 0


def test_fixed_wheel_prefix_is_direct_on_every_cut() -> None:
    for depth in range(6):
        W = prod(_PRIMES[:depth])
        count = 0
        for cut in range(2 * W + 3):
            if cut:
                count += int(gcd(cut, W) == 1)
            assert fixed_wheel_rank(cut, depth) == count
