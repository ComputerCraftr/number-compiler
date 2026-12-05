"""Exact balanced native count, pre-allocation budgets, and production dispatch."""

from __future__ import annotations

import json
from contextlib import closing
from math import isqrt
from random import Random

import pytest

from number_compiler.api import cli
from number_compiler.api.cli_requests import parse_request
from number_compiler.api.cli_types import QueryRequest
from number_compiler.api.query_types import PrimeTermQuery
from number_compiler.sequences.prime import balanced_count
from number_compiler.sequences.prime import select as select_module
from number_compiler.sequences.prime.select import (
    PrimePrefixRank,
    nth_prime_at_or_after,
)
from tests.support.private_attributes import private_test_attribute

native = pytest.mark.skipif(
    not balanced_count.available(), reason="optional native extension not built"
)


def prefix_counts(limit: int) -> list[int]:
    """Independent chronological test oracle; never used by the selector."""
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = b"\x00" * ((limit - p * p) // p + 1)
    out = [0]
    for bit in sieve[1:]:
        out.append(out[-1] + bit)
    return out


def context(
    *,
    hybrid: bool = False,
    work: int = 50_000_000,
    states: int = 131_072,
    stages: int = 4096,
) -> PrimePrefixRank:
    return PrimePrefixRank(
        max_work=work,
        max_states=states,
        max_stages=stages,
        _balanced=True,
        _balanced_segmented=hybrid,
        _balanced_strict=True,
    )


@pytest.mark.validation
@native
@pytest.mark.parametrize("hybrid", (False, True))
def test_random_nonmonotone_cuts_and_reuse(hybrid: bool) -> None:
    expected = prefix_counts(200_000)
    rng = Random(792861)
    cuts = [(2, hi) for hi in range(2, 101)]
    cuts += [
        (lo, hi)
        for hi in (10, 11, 12, 49, 121, 1331, 14641, 161051)
        for lo in (2, hi - 1, hi)
    ]
    for _ in range(700):
        hi = rng.randrange(2, 200_002)
        lo = rng.randrange(2, hi + 1)
        cuts.append((lo, hi))
    rank = context(hybrid=hybrid)
    with closing(rank):
        for lo, hi in cuts:
            assert (
                rank.count_prime_interval(lo, hi) == expected[hi - 1] - expected[lo - 1]
            )
        assert rank.covered_root == 2
        assert rank.dag.factor_count == 1
        c = rank.dag.ledger.counters
        assert c["prime_balanced_profile_builds"] < 15
        assert c["prime_balanced_profile_hits"] > 0
        if not hybrid:
            assert c.get("prime_balanced_candidate_slots", 0) == 0
            assert c.get("prime_balanced_basis_slots", 0) == 0
            assert c.get("prime_balanced_basis_primes", 0) == 0
    assert rank.dag.ledger.entries == rank.dag.ledger.nodes == 0


@pytest.mark.validation
@native
def test_broad_count_and_fixed_wheel_seams(monkeypatch: pytest.MonkeyPatch) -> None:
    def forbidden(*args: object, **kwargs: object) -> None:
        pytest.fail("basis-free log attempted legacy coverage")

    monkeypatch.setattr(PrimePrefixRank, "cover", forbidden)
    with closing(context()) as rank:
        assert rank.count_leq(10**9) == 50_847_534
        assert rank.count_prime_interval(991_611_393, 10**9 + 1) == 404_819
        assert rank.count_prime_interval(932_891_137, 10**9 + 1) == 3_244_024
        assert rank.count_prime_interval(999_999_937, 999_999_938) == 1
        assert rank.count_prime_interval(2, 12) == 5
        assert rank.dag.factor_count == 1


@pytest.mark.validation
@native
@pytest.mark.parametrize("hybrid", (False, True))
def test_budget_exact_boundary_and_disposal(hybrid: bool) -> None:
    lo, hi = (999_001, 1_000_001) if hybrid else (2, 1_000_001)
    with closing(context(hybrid=hybrid)) as rank:
        result = rank.count_prime_interval(lo, hi)
        used = rank.dag.work
        owner = private_test_attribute(rank, "_balanced_owner")
        assert isinstance(owner, balanced_count.BalancedCountOwner)
        peak = owner.peak_rows
    with closing(context(hybrid=hybrid, work=used, states=peak)) as exact:
        assert exact.count_prime_interval(lo, hi) == result
        assert exact.dag.work == used
    for kwargs, message in (
        ({"work": used - 1}, "work"),
        ({"states": peak - 1}, "state"),
        ({"stages": 1}, "stage"),
    ):
        refusal = context(hybrid=hybrid, **kwargs)
        with closing(refusal):
            with pytest.raises(ValueError, match=f"prime {message} budget exceeded"):
                refusal.count_prime_interval(lo, hi)
            assert refusal.dag.ledger.entries == refusal.dag.factor_count
            assert refusal.dag.ledger.counters["prime_balanced_refusals"] == 1
            assert refusal.dag.max_work is not None
            assert refusal.dag.work <= refusal.dag.max_work
        assert refusal.dag.ledger.entries == refusal.dag.ledger.nodes == 0


@pytest.mark.validation
@native
@pytest.mark.parametrize(
    "start,index,expected",
    (
        (3, 999_998, 15_485_863),
        (882_389, 32_767, 1_338_811),
        (991_611_393, 404_818, 999_999_937),
        (932_891_137, 3_244_023, 999_999_937),
    ),
)
def test_actual_selector_both_modes(start: int, index: int, expected: int) -> None:
    result, pure = nth_prime_at_or_after(
        start, index, max_work=50_000_000, count_mode="balanced"
    )
    result2, hybrid = nth_prime_at_or_after(
        start, index, max_work=50_000_000, count_mode="hybrid"
    )
    assert result == result2 == expected
    assert (pure.block_compilations, pure.expansion_rounds, pure.descent_rounds) == (
        hybrid.block_compilations,
        hybrid.expansion_rounds,
        hybrid.descent_rounds,
    )
    pc, hc = dict(pure.scheduler_counters), dict(hybrid.scheduler_counters)
    assert pure.discovery_queries == hybrid.discovery_queries == 0
    assert (
        pc.get("prime_balanced_basis_slots", 0)
        == pc.get("prime_balanced_candidate_slots", 0)
        == 0
    )
    assert pure.native_work is not None
    assert 0 < pure.native_work <= pure.projection_work
    assert hc["prime_balanced_candidate_slots"] > 0
    assert hc["prime_balanced_basis_slots"] > 0
    assert pc["prime_balanced_profile_hits"] > 0


@pytest.mark.validation
@native
def test_public_balanced_millionth_and_cli_modes(
    capsys: pytest.CaptureFixture[str],
) -> None:
    result, m = nth_prime_at_or_after(2, 999_999, count_mode="balanced")
    assert result == 15_485_863
    assert m.projection_work <= 1_000_000
    assert dict(m.scheduler_counters).get("prime_balanced_candidate_slots", 0) == 0
    assert (
        cli.main(
            [
                "prime",
                "--nth",
                "32767",
                "--start",
                "882389",
                "--prime-count-mode",
                "hybrid",
                "--info",
                "metrics",
                "--format",
                "json",
            ]
        )
        == 0
    )
    payload = json.loads(capsys.readouterr().out)
    assert payload["value"] == "1338811"
    assert (
        payload["info"]["metrics"]["prime_scheduler_counters"][
            "prime_balanced_segmented_queries"
        ]
        > 0
    )


def test_mode_parser_and_unavailable_kernel(monkeypatch: pytest.MonkeyPatch) -> None:
    req = parse_request(["prime", "--nth", "3", "--prime-count-mode", "balanced"])
    assert isinstance(req, QueryRequest) and isinstance(req.execution, PrimeTermQuery)
    assert req.execution.prime_count_mode == "balanced"
    monkeypatch.setattr(balanced_count, "_load", lambda: None)
    with pytest.raises(ValueError, match="kernel not installed"):
        nth_prime_at_or_after(2, 8192, count_mode="balanced")
    assert nth_prime_at_or_after(2, 3, count_mode="auto")[0] == 7


def test_auto_admission_preserves_short_and_custom_paths(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[bool] = []

    def capture(*args: object, **kwargs: object) -> None:
        calls.append(bool(kwargs["_balanced"]))

    monkeypatch.setattr(balanced_count, "default_on_host", lambda: True)
    monkeypatch.setattr(balanced_count, "available", lambda: False)
    assert nth_prime_at_or_after(2, 4097)[0] == 38903
    monkeypatch.setattr(select_module, "_nth_prime_at_or_after", capture)
    nth_prime_at_or_after(2, 4097)
    assert calls[-1] is False
    monkeypatch.setattr(balanced_count, "available", lambda: True)
    for start, index, max_work in (
        (2, 99, 1_000_000),
        (10_000, 3, 1_000_000),
        (2, 4097, 1_000_001),
    ):
        nth_prime_at_or_after(start, index, max_work=max_work)
        assert calls[-1] is False
    monkeypatch.setattr(balanced_count, "default_on_host", lambda: False)
    nth_prime_at_or_after(2, 4097)
    assert calls[-1] is False


def test_auto_domain_boundary_keeps_legacy_dispatch(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[bool] = []

    def capture(*args: object, **kwargs: object) -> None:
        calls.append(bool(kwargs["_balanced"]))

    monkeypatch.setattr(select_module, "_nth_prime_at_or_after", capture)
    monkeypatch.setattr(balanced_count, "default_on_host", lambda: True)
    monkeypatch.setattr(balanced_count, "available", lambda: True)
    for start, index in ((2**24, 4097), (10**12 - 1, 4097), (2, 1_000_001)):
        nth_prime_at_or_after(start, index)
        assert calls[-1] is False


@pytest.mark.validation
@native
@pytest.mark.parametrize(
    "start,index,expected",
    [
        (2, 9999, 104729),
        (2, 249999, 3497861),
        (882389, 4097, 938681),
        (10_000_000, 10_000, 10160551),
    ],
)
def test_auto_uses_budgeted_balanced_owner(
    monkeypatch: pytest.MonkeyPatch, start: int, index: int, expected: int
) -> None:
    monkeypatch.setattr(balanced_count, "default_on_host", lambda: True)
    value, metrics = nth_prime_at_or_after(start, index)
    assert value == expected
    counters = dict(metrics.scheduler_counters)
    assert metrics.native_work is not None and metrics.native_work > 0
    assert counters.get("prime_balanced_candidate_slots", 0) == 0
    assert metrics.projection_work <= 1_000_000


@pytest.mark.validation
@native
def test_no_fallback_after_explicit_domain_refusal() -> None:
    with closing(context()) as rank:
        with pytest.raises(ValueError, match="native domain"):
            rank.count_prime_interval(10**12, 10**12 + 2)
        assert rank.dag.factor_count == 1


@pytest.mark.validation
@native
def test_native_work_is_separate_from_successor_scheduler() -> None:
    value, metrics = nth_prime_at_or_after(2, 10_000, count_mode="balanced")
    assert value == 104743
    counters = dict(metrics.scheduler_counters)
    assert metrics.scheduler_work is None
    assert metrics.scheduler_allocations is None
    assert metrics.native_work is not None and metrics.native_work > 0
    assert metrics.native_peak_rows is not None and metrics.native_peak_rows > 0
    assert "prime_balanced_native_work" not in counters
    assert "prime_balanced_peak_rows" not in counters
