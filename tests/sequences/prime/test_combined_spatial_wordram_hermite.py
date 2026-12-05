"""Production owner gates for NC41/NC43 combined native macrocell cutover."""

from __future__ import annotations

from contextlib import closing
from math import comb, gcd, isqrt, prod
from random import Random

import pytest

from number_compiler.hashlife.execution.source_image_inventory import SourceImageDemand
from number_compiler.hashlife.execution.tile_scheduler import TileScheduler
from number_compiler.sequences.prime import balanced_count
from number_compiler.sequences.prime.carry_hermite_band import (
    SWAP,
    UNITS,
    carry_cut,
    carry_defect,
    carry_morph,
    spatial_word_hermite,
    swap_action,
    weighted_prefix,
    word_action,
)
from number_compiler.sequences.prime.coprime_rank import CoprimeRankDAG
from number_compiler.sequences.prime.select import (
    PrimePrefixRank,
    nth_prime_at_or_after,
)
from number_compiler.sequences.prime.successor_action import PrimeSuccessorActionArena
from number_compiler.sequences.prime.successor_action_contracts import (
    PrimeSuccessorSource,
)
from number_compiler.sequences.prime.successor_image_adapter import (
    PrimeSuccessorImageAdapter,
)
from tests.support.private_attributes import private_test_attribute

FACTORS = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)


def forbid(*args: object, **kwargs: object) -> None:
    raise AssertionError("admitted macrocell opened a rank/primitive child")


def literal_hist(a: int, h: tuple[int, ...]) -> tuple[int, ...]:
    x = 0
    for d in reversed(SWAP):
        original = 14 if d == 1 else 1 if d == 14 else d
        B = 16 ** h[original - 1]
        x = x * B + d * (B - 1) // 15
    x *= a
    counts = [0] * 16
    while x:
        x, d = divmod(x, 16)
        counts[d] += 1
    return tuple(counts[1:])


def literal_defect(s: int, z: int, d: int) -> int:
    a = 15 * z + s
    L = max(4, (a.bit_length() + 3) // 4 + 2)
    h = (L,) * 15
    return literal_hist(a, h)[d - 1] - L


def direct_weight(s: int, z: int, d: int, j: int, sigma: int, signed: bool) -> int:
    if z < j:
        return 0
    e = literal_defect(s, z, d)
    return comb(z, j) * int(pow(sigma, z - j)) * ((-1 if e & 1 else 1) if signed else e)


def test_native_band_packet_all_inlets_and_warm_hashlife(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    rng = Random(7431)
    for depth in range(6, 10):
        factors = FACTORS[:depth]
        q = FACTORS[depth]
        W = prod(factors)
        dag = CoprimeRankDAG(factors + (q,), max_work=20_000_000)
        arena = PrimeSuccessorActionArena(
            dag, q, parent_depth=depth, forbidden_residues=(0, 2, 5)
        )
        adapter = PrimeSuccessorImageAdapter(arena)
        scheduler = TileScheduler.source_only(dag.ledger)
        scheduler.register_source_image_adapter(adapter)
        try:
            with monkeypatch.context() as mp:
                mp.setattr(dag, "count", forbid)
                mp.setattr(dag, "count_progression_interval", forbid)
                mp.setattr(adapter, "apply_primitive", forbid)
                for _ in range(35):
                    start = rng.randrange(W * q) + W * q * 10**30
                    width = rng.randrange(1, 512)
                    phase = rng.randrange(q)
                    parent = sum(gcd(start + i, W) == 1 for i in range(1, width + 1))
                    deleted = sum(
                        gcd(start + i, W) == 1 and (phase + i) % q in (0, 2, 5)
                        for i in range(1, width + 1)
                    )
                    result = arena.interval_effect(start, width, phase)
                    assert (result.parent_survivors, result.deleted_survivors) == (
                        parent,
                        deleted,
                    )
                phase = 4
                copies = 2**150 + 17
                width = W * q * copies + 251
                image = scheduler.source_image(
                    adapter,
                    PrimeSuccessorSource(arena.descriptor_id, phase),
                    arena.prefix(width),
                )
                mass = prod(p - 1 for p in factors) * (q - 3)
                fringe = sum(
                    gcd(i, W) == 1 and (i + phase) % q not in (0, 2, 5)
                    for i in range(1, 252)
                )
                assert (
                    scheduler.source_projection(
                        adapter, image, SourceImageDemand("rank-before", (width,))
                    ).value
                    == mass * copies + fringe
                )
                assert (
                    dag.ledger.counters.get("source_image_primitive_applications", 0)
                    == 0
                )
                if balanced_count.available():
                    assert dag.ledger.counters["prime_spatial_wordram_bands"] > 0
                mp.setattr(arena, "interval_effect", forbid)
                assert (
                    scheduler.source_image(
                        adapter,
                        PrimeSuccessorSource(arena.descriptor_id, phase),
                        arena.prefix(width),
                    )
                    == image
                )
        finally:
            scheduler.dispose_source_images()
            arena.close()
            dag.close()
        assert dag.ledger.entries == dag.ledger.nodes == 0


@pytest.mark.parametrize("s", UNITS)
def test_carry_morph_guard_and_selected_native_portable(s: int) -> None:
    rng = Random(20261130 + s)
    m = carry_morph(s)
    assert len(m.transitions) == 54
    with closing(CoprimeRankDAG((2,), max_work=30_000_000)) as dag:
        for _ in range(12):
            z = rng.randrange(1, 1 << 40)
            a = 15 * z + s
            action = swap_action(a)
            h = tuple(x + rng.randrange(0, 3) for x in action.guard)
            assert action.apply(h) == literal_hist(a, h)
            assert action.defect == carry_defect(s, z)[1:]
            t = rng.randrange(15)
            assert len(carry_cut(s, z, t)) == 8
        for d in (1, 5, 15):
            for signed in (False, True):
                for sigma in (-1, 1):
                    N = 201
                    j = 13
                    mask = bytes((1, 0, 1, 0, 0, 1, 1))
                    want = (
                        sum(
                            direct_weight(s, z, d, j, sigma, signed)
                            for z in range(N)
                            if mask[z % 7]
                        )
                        % 8
                    )
                    assert weighted_prefix(dag, s, d, N, j, sigma, signed, mask) == want
                    assert (
                        weighted_prefix(
                            dag, s, d, N, j, sigma, signed, mask, portable=True
                        )
                        == want
                    )
    assert dag.ledger.entries == dag.ledger.nodes == 0


def test_authenticated_weighted_wheel_and_actual_primes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    dag = CoprimeRankDAG(FACTORS[:5], max_work=50_000_000)
    arena = PrimeSuccessorActionArena(dag, 11, parent_depth=4)
    adapter = PrimeSuccessorImageAdapter(arena)
    scheduler = TileScheduler.source_only(dag.ledger)
    scheduler.register_source_image_adapter(adapter)
    try:
        W = 210
        q = 11
        s = 1
        d = 5
        phase = 3
        monkeypatch.setattr(dag, "count", forbid)
        monkeypatch.setattr(dag, "count_progression_interval", forbid)
        monkeypatch.setattr(adapter, "apply_primitive", forbid)
        N = 16**36 + 123
        stop = 15 * (N - 1) + s
        j = N - 7
        action = arena.prefix(stop)
        source = PrimeSuccessorSource(arena.descriptor_id, phase)
        demand = SourceImageDemand("carry-hermite", (0, stop, s, d, j, -1, False))
        image = scheduler.source_image_demanded(adapter, source, action, demand)
        want = (
            sum(
                direct_weight(s, z, d, j, -1, False)
                for z in range(j, N)
                if gcd(15 * z + s, W) == 1 and (15 * z + s + phase) % q
            )
            % 8
        )
        assert scheduler.source_projection(adapter, image, demand).value == want
        assert dag.ledger.counters.get("source_image_primitive_applications", 0) == 0
        if balanced_count.available():
            assert dag.ledger.counters["prime_spatial_hermite_native_bands"] > 0
        monkeypatch.setattr(arena, "carry_hermite_band", forbid)
        assert scheduler.source_projection(adapter, image, demand).value == want
    finally:
        scheduler.dispose_source_images()
        arena.close()
        dag.close()
    assert dag.ledger.entries == dag.ledger.nodes == 0
    # This is a real prime-restricted readout, not a wheel-survivor claim
    # beyond coverage. The same production partial source image is reused.
    with closing(
        PrimePrefixRank(max_work=20_000_000, max_states=131072, max_stages=4096)
    ) as rank:
        rank.cover(169)
        assert rank.dag.last_factor == 13
        want = (
            sum(
                direct_weight(1, (a - 1) // 15, 5, 1, -1, False)
                for a in range(2, 170)
                if a % 15 == 1 and all(a % p for p in range(2, isqrt(a) + 1))
            )
            % 8
        )
        assert rank.carry_hermite_interval(2, 170, 1, 5, 1, -1) == want
        with pytest.raises(ValueError, match="square-bound"):
            rank.carry_hermite_interval(2, 171, 1, 5, 1, -1)
    assert rank.dag.ledger.entries == rank.dag.ledger.nodes == 0


def test_warm_prime_hermite_uses_the_issued_prefix_without_snapshot(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with closing(
        PrimePrefixRank(max_work=20_000_000, max_states=131072, max_stages=4096)
    ) as rank:
        rank.cover(169)
        expected = rank.carry_hermite_interval(2, 170, 1, 5, 1, -1)

        def forbid_snapshot(_rank: CoprimeRankDAG) -> tuple[int, ...]:
            raise AssertionError("warm Hermite query copied the prime factor source")

        def forbid_leaf(*_args: object, **_kwargs: object) -> None:
            raise AssertionError("warm Hermite query repeated a spatial band")

        monkeypatch.setattr(CoprimeRankDAG, "primes", property(forbid_snapshot))
        monkeypatch.setattr(
            PrimeSuccessorActionArena, "carry_hermite_band", forbid_leaf
        )
        assert rank.carry_hermite_interval(2, 170, 1, 5, 1, -1) == expected
        assert rank.dag.ledger.counters["source_image_projection_hits"] >= 1
    assert rank.dag.ledger.entries == rank.dag.ledger.nodes == 0


def test_powered_word_and_spatial_hermite_no_occurrence_replay() -> None:
    word = (7, 10, 2, 11)
    N = 10**100 + 12345
    m = carry_morph(1)
    macro = word_action(1, word)
    result = macro.power(N)
    assert result.width == 4 * N
    first, second = macro.defect(), macro.power(2).defect()
    assert result.defect() == tuple(
        a + (N - 1) * (b - a) for a, b in zip(first, second, strict=True)
    )
    with closing(CoprimeRankDAG((2,), max_work=10_000_000)) as dag:
        assert spatial_word_hermite(dag, 1, 1, word, N, 4 * N - 10, 1) == 6
        assert spatial_word_hermite(dag, 1, 1, word, N, 4 * N - 10, -1) == 2
        for n in range(1, 9):
            raw: list[int] = []
            c = 0
            for t in word * n + (0, 0):
                raw.append(m.raw[c][t][1])
                c = m.transitions[c][t]
            for sigma in (1, -1):
                for j in (0, 3, 4 * n - 3):
                    want = (
                        sum(
                            v * comb(t, j) * pow(sigma, t - j)
                            for t, v in enumerate(raw)
                            if t >= j
                        )
                        % 8
                    )
                    assert spatial_word_hermite(dag, 1, 1, word, n, j, sigma) == want
    assert dag.ledger.entries == dag.ledger.nodes == 0


@pytest.mark.skipif(
    not balanced_count.available(), reason="native prime extension absent"
)
@pytest.mark.validation
def test_explicit_public_native_and_small_macro_before_native(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    value, metrics = nth_prime_at_or_after(
        2, 10000, shared_cache=True, count_mode="balanced"
    )
    assert value == 104743
    assert dict(metrics.scheduler_counters)["prime_balanced_log_queries"] > 0
    with closing(
        PrimePrefixRank(
            max_work=1_000_000, max_states=131072, max_stages=4096, _balanced=True
        )
    ) as rank:
        rank.cover(169)
        monkeypatch.setattr(balanced_count.BalancedCountOwner, "count", forbid)
        assert rank.count_prime_interval(2, 170) == 39
        assert private_test_attribute(rank, "_balanced_owner") is None


def test_distinct_hermite_cuts_share_the_authenticated_prefix(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_PRIME_HERMITE_PREFIX", "1")
    calls: list[tuple[int, int, int, int]] = []
    original = PrimeSuccessorActionArena.carry_hermite_band

    def record(
        self: PrimeSuccessorActionArena,
        start: int,
        width: int,
        phase: int,
        s: int,
        digit: int,
        order: int,
        sigma: int = 1,
        signed: bool = False,
        *,
        portable: bool = False,
    ) -> int:
        calls.append((start, width, phase, sigma))
        return original(
            self, start, width, phase, s, digit, order, sigma, signed, portable=portable
        )

    monkeypatch.setattr(PrimeSuccessorActionArena, "carry_hermite_band", record)
    with closing(
        PrimePrefixRank(max_work=20_000_000, max_states=131072, max_stages=4096)
    ) as rank:
        rank.cover(169)
        for lower in (2, 50, 80):
            want = (
                sum(
                    direct_weight(1, (a - 1) // 15, 5, 1, -1, False)
                    for a in range(lower, 170)
                    if a % 15 == 1 and all(a % p for p in range(2, isqrt(a) + 1))
                )
                % 8
            )
            assert rank.carry_hermite_interval(lower, 170, 1, 5, 1, -1) == want
        assert sum(width == 169 for _, width, _, _ in calls) == 1
        assert all(start == 0 and phase == 0 for start, _, phase, _ in calls)
        before = len(calls)
        rank.carry_hermite_interval(50, 170, 1, 5, 1, 1)
        assert len(calls) == before + 2
    assert rank.dag.ledger.entries == rank.dag.ledger.nodes == 0
