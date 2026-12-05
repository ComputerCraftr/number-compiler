"""Production native count reuse, including partial triples and resource refusal."""

from __future__ import annotations

from contextlib import closing
from math import isqrt
from random import Random

import pytest

from number_compiler.sequences.prime import balanced_count
from number_compiler.sequences.prime.select import PrimePrefixRank
from tests.support.private_attributes import private_test_attribute

pytestmark = [
    pytest.mark.validation,
    pytest.mark.skipif(
        not balanced_count.available(), reason="native prime extension absent"
    ),
]
PREFIX = "prime_balanced_"


class SegmentedOracle:
    """Independent Python segmented Eratosthenes (validation, not timed)."""

    def __init__(self, maximum: int) -> None:
        n = isqrt(maximum)
        flags = bytearray(b"\x01") * (n + 1)
        flags[:2] = b"\x00\x00"
        for p in range(2, isqrt(n) + 1):
            if flags[p]:
                flags[p * p :: p] = b"\x00" * ((n - p * p) // p + 1)
        self.primes = tuple(p for p in range(2, n + 1) if flags[p])

    def count(self, lower: int, upper: int) -> int:
        total = 0
        for lo in range(lower, upper, 1 << 20):
            hi = min(upper, lo + (1 << 20))
            flags = bytearray(b"\x01") * (hi - lo)
            for p in self.primes:
                if p * p >= hi:
                    break
                first = max(p * p, ((lo + p - 1) // p) * p)
                if first < hi:
                    flags[first - lo :: p] = b"\x00" * ((hi - 1 - first) // p + 1)
            if lo < 2:
                flags[: min(2 - lo, hi - lo)] = b"\x00" * min(2 - lo, hi - lo)
            total += flags.count(1)
        return total


def context(
    policy: tuple[int, int, bool], *, work: int = 50_000_000, states: int = 131_072
) -> PrimePrefixRank:
    mode, capacity, hybrid = policy
    return PrimePrefixRank(
        max_states=states,
        max_work=work,
        max_stages=4096,
        _balanced=True,
        _balanced_strict=True,
        _balanced_segmented=hybrid,
        _balanced_terminal_cache=(mode, capacity),
    )


def test_joint_cache_survives_profile_growth_and_disposes() -> None:
    oracle = SegmentedOracle(1_100_000_000)
    cuts = [
        (991_611_393, 1_000_000_001),
        (1_099_983_617, 1_100_000_001),
        (991_611_393, 1_000_000_001),
        (932_891_137, 1_000_000_001),
    ]
    expected = [oracle.count(lo, hi) for lo, hi in cuts]
    with closing(context((2, 16384, False))) as rank:
        for (lo, hi), n in zip(cuts, expected, strict=True):
            assert rank.count_prime_interval(lo, hi) == n
        c = rank.dag.ledger.counters
        assert c[PREFIX + "profile_builds"] == 2
        assert c[PREFIX + "pair_cache_hits"] > 0
        assert c[PREFIX + "partial_triple_hits"] > 0
        assert c[PREFIX + "residual_probes"] > 0
        assert (
            c.get(PREFIX + "basis_slots", 0)
            == c.get(PREFIX + "candidate_slots", 0)
            == 0
        )
        owner = private_test_attribute(rank, "_balanced_owner")
        assert isinstance(owner, balanced_count.BalancedCountOwner)
        assert owner.cache_rows == 16384
        assert rank.dag.ledger.entries == rank.dag.factor_count + owner.rows
    assert rank.dag.ledger.entries == rank.dag.ledger.nodes == 0


def test_cache_is_optional_scratch_reclamation() -> None:
    oracle = SegmentedOracle(10**9)
    with closing(context((2, 16384, True), states=83_000)) as rank:
        assert rank.count_prime_interval(991_611_393, 10**9 + 1) == 404819
        owner = private_test_attribute(rank, "_balanced_owner")
        assert isinstance(owner, balanced_count.BalancedCountOwner)
        assert owner.cache_rows == 16384
        assert rank.count_prime_interval(999_950_001, 10**9 + 1) == oracle.count(
            999_950_001, 10**9 + 1
        )
        assert owner.cache_rows == 0
        assert rank.dag.ledger.counters[PREFIX + "terminal_cache_discards"] == 1
        assert owner.peak_rows <= 83_000
        assert rank.dag.ledger.entries == rank.dag.factor_count + owner.rows
    assert rank.dag.ledger.entries == rank.dag.ledger.nodes == 0


@pytest.mark.parametrize("mode", (1, 2))
def test_evictions_and_nonmonotone_intervals(mode: int) -> None:
    rng = Random(210_923)
    oracle = SegmentedOracle(10**9)
    cuts: list[tuple[int, int]] = []
    for _i in range(180):
        hi = rng.choice((10**6, 10**7, 10**8, 10**9)) - rng.randrange(0, 4096)
        lo = hi - rng.randrange(1, 32768)
        cuts.append((lo, hi))
    cuts.extend(cuts[::3])
    with closing(context((mode, 256, False), work=500_000_000)) as rank:
        for lo, hi in cuts:
            assert rank.count_prime_interval(lo, hi) == oracle.count(lo, hi)
        assert rank.dag.ledger.counters[PREFIX + "terminal_cache_replacements"] > 0
        owner = private_test_attribute(rank, "_balanced_owner")
        assert isinstance(owner, balanced_count.BalancedCountOwner)
        assert owner.cache_rows == 256
    assert rank.dag.ledger.entries == rank.dag.ledger.nodes == 0


def test_refusal_disposes_retained_cache_and_profile() -> None:
    lo, hi = 991_611_393, 10**9 + 1
    with closing(context((2, 16384, False))) as rank:
        assert rank.count_prime_interval(lo, hi) == 404819
        first = rank.dag.work
        assert rank.count_prime_interval(lo, hi) == 404819
        used = rank.dag.work
    with closing(context((2, 16384, False), work=used)) as exact:
        assert exact.count_prime_interval(lo, hi) == 404819
        assert exact.count_prime_interval(lo, hi) == 404819
        assert exact.dag.work == used
    with closing(context((2, 16384, False), work=used - 1)) as refused:
        assert refused.count_prime_interval(lo, hi) == 404819
        assert refused.dag.work == first
        with pytest.raises(ValueError, match="prime work budget exceeded"):
            refused.count_prime_interval(lo, hi)
        assert refused.dag.work <= used - 1
        assert refused.dag.ledger.entries == refused.dag.factor_count
        assert refused.dag.ledger.counters[PREFIX + "refusals"] == 1
    assert refused.dag.ledger.entries == refused.dag.ledger.nodes == 0


def test_narrow_only_never_allocates_terminal_cache() -> None:
    with closing(context((2, 16384, True))) as rank:
        assert rank.count_prime_interval(99_999_901, 100_000_001) == SegmentedOracle(
            10**8
        ).count(99_999_901, 100_000_001)
        owner = private_test_attribute(rank, "_balanced_owner")
        assert isinstance(owner, balanced_count.BalancedCountOwner)
        assert owner.cache_rows == owner.rows == 0
        assert rank.dag.ledger.counters.get(PREFIX + "terminal_cache_writes", 0) == 0
