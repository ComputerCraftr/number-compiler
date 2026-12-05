"""Independent literal controls for the bounded balanced-valley source."""

from collections import Counter
from contextlib import closing
from math import isqrt
from unittest.mock import patch

import pytest

from number_compiler.sequences.prime.select import PrimePrefixRank


def _primes(lo: int, hi: int) -> list[int]:
    return [
        n for n in range(lo + 1, hi + 1) if all(n % d for d in range(2, isqrt(n) + 1))
    ]


def _physical_step(histogram: tuple[int, ...], p: int) -> tuple[int, ...]:
    # Actual units-first physical valley; build and multiply the literal word.
    zero, *h = histogram
    low = [(d, (h[d - 1] + 1) // 2) for d in range(15, 0, -1)]
    high = [(d, h[d - 1] // 2) for d in range(1, 16)]
    runs = low + ([(0, zero)] if any(length for _, length in high) else []) + high
    word = "".join(format(d, "x") * length for d, length in reversed(runs))
    counts = Counter(format(p * int(word, 16), "x"))
    return tuple(counts[format(d, "x")] for d in range(16))


@pytest.mark.parametrize(("lower", "upper"), [(8, 10), (8, 16), (31, 62), (100, 200)])
def test_source_endpoint_and_labels_match_literal_rows(lower: int, upper: int) -> None:
    center = (upper.bit_length() + 3) // 4
    h = tuple(range(2 * center + 1, 2 * center + 16))
    physical = (center,) + h
    primes = _primes(lower, upper)
    for p in primes:
        physical = _physical_step(physical, p)
    with closing(
        PrimePrefixRank(max_states=100_000, max_work=1_000_000, max_stages=4096)
    ) as rank:
        before = rank.dag.factor_count
        with rank.balanced_valley(h, lower, upper, center) as band:
            assert band.endpoint() == physical[1:]
            assert band.center_lower_bound() <= physical[0]
            assert band.first_label() == (primes[0] if primes else None)
            assert band.last_label() == (primes[-1] if primes else None)
            work = rank.dag.work
            assert band.first_label() == (primes[0] if primes else None)
            assert band.last_label() == (primes[-1] if primes else None)
            assert rank.dag.work == work + 2
            assert rank.dag.factor_count == before


def test_source_binding_and_refusals() -> None:
    with closing(
        PrimePrefixRank(max_states=100_000, max_work=1_000_000, max_stages=4096)
    ) as rank:
        with pytest.raises(ValueError, match="guard"):
            rank.balanced_valley((1,) * 15, 100, 200, 0)
        with pytest.raises(ValueError, match="guard"):
            rank.balanced_valley((4,) * 15, 100, 200, 1)
        with pytest.raises(ValueError, match="invalid"):
            rank.balanced_valley((4,) * 15, 100, 201, 2)
        with rank.balanced_valley((4,) * 15, 100, 200, 2) as band:
            with patch.object(band, "_product", 9):
                with pytest.raises(ValueError, match="binding changed"):
                    band.endpoint()
            rank.dag.append_consecutive_factor(3)
            with pytest.raises(ValueError, match="changed"):
                band.first_label()
    with closing(
        PrimePrefixRank(max_states=100_000, max_work=10, max_stages=4096)
    ) as rank:
        with pytest.raises(ValueError, match="work budget"):
            rank.balanced_valley((8,) * 15, 1000, 2000, 4)
        assert rank.dag.ledger.entries == rank.dag.factor_count
    with closing(
        PrimePrefixRank(max_states=100_000, max_work=1_000_000, max_stages=4096)
    ) as rank:
        with pytest.raises(ValueError, match="state budget"):
            rank.balanced_valley((100,) * 15, 1 << 69, 1 << 70, 20)


def test_empty_interval_and_unbounded_histogram_counts() -> None:
    histogram = tuple((1 << 130) + n for n in range(1, 16))
    with closing(
        PrimePrefixRank(max_states=100_000, max_work=1_000_000, max_stages=4096)
    ) as rank:
        with rank.balanced_valley(histogram, 5, 5, 0) as empty:
            assert empty.endpoint() == histogram
            assert empty.first_label() is empty.last_label() is None
        with rank.balanced_valley(histogram, 5, 7, 1) as band:
            expected = [0] * 15
            for digit, count in enumerate(histogram, 1):
                expected[(7 * digit - 1) % 15] = count
            assert band.endpoint() == tuple(expected)
            assert band.first_label() == band.last_label() == 7


def test_larger_band_does_not_acquire_prime_labels() -> None:
    lower, upper, center = 1024, 2048, 8
    histogram = tuple(range(40, 55))
    primes = _primes(lower, upper)
    physical = (center,) + histogram
    for p in primes:
        physical = _physical_step(physical, p)
    with closing(
        PrimePrefixRank(max_states=100_000, max_work=1_000_000, max_stages=4096)
    ) as rank:
        retained = rank.dag.ledger.nodes
        with patch.object(
            rank.dag, "factor_at", side_effect=AssertionError("factor scan")
        ):
            with rank.balanced_valley(histogram, lower, upper, center) as band:
                assert band.endpoint() == physical[1:]
                assert band.first_label() == primes[0]
                assert band.last_label() == primes[-1]
                assert rank.dag.factor_count == 1
            assert rank.dag.ledger.nodes == retained
            with pytest.raises(ValueError, match="closed"):
                band.endpoint()


@pytest.mark.parametrize(("lower", "upper"), [(8, 10), (8, 16), (31, 62), (100, 200)])
def test_inert_and_split_reuse_issued_support(lower: int, upper: int) -> None:
    center = (upper.bit_length() + 3) // 4
    histogram = tuple(range(2 * center + 1, 2 * center + 16))
    primes = _primes(lower, upper)
    with closing(
        PrimePrefixRank(max_states=100_000, max_work=1_000_000, max_stages=4096)
    ) as rank:
        with rank.balanced_valley(histogram, lower, upper, center) as band:
            with patch(
                "number_compiler.sequences.prime.balanced_valley._fresh",
                side_effect=AssertionError("support reacquired"),
            ):
                for branch, residue in (("inert", 3), ("split", 1)):
                    # Keep the branch narrowed to the API's supported literals.
                    selected = [p for p in primes if p % 4 == residue]
                    physical = (center,) + histogram
                    for p in selected:
                        physical = _physical_step(physical, p)
                    if branch == "inert":
                        endpoint = band.endpoint("inert")
                        first, last = (
                            band.first_label("inert"),
                            band.last_label("inert"),
                        )
                    else:
                        endpoint = band.endpoint("split")
                        first, last = (
                            band.first_label("split"),
                            band.last_label("split"),
                        )
                    assert endpoint == physical[1:]
                    assert first == (selected[0] if selected else None)
                    assert last == (selected[-1] if selected else None)
                assert rank.dag.factor_count == 1
            with patch.object(band, "_inert", 9):
                with pytest.raises(ValueError, match="branch binding"):
                    band.endpoint("inert")


def test_single_label_is_reused_across_both_demands() -> None:
    with closing(
        PrimePrefixRank(max_states=100_000, max_work=1_000_000, max_stages=4096)
    ) as rank:
        with rank.balanced_valley((4,) * 15, 5, 7, 1) as band:
            assert band.first_label("inert") == 7
            with patch.object(
                band, "_label", side_effect=AssertionError("repeated search")
            ):
                assert band.last_label("inert") == 7
            with patch.object(band, "_first", (0, 11, 0)):
                with pytest.raises(ValueError, match="label binding"):
                    band.first_label("inert")


def test_empty_label_slots_are_reused_and_released() -> None:
    with closing(
        PrimePrefixRank(max_states=100_000, max_work=1_000_000, max_stages=4096)
    ) as rank:
        baseline = rank.dag.ledger.nodes
        band = rank.balanced_valley((2,) * 15, 5, 7, 1)
        assert band.first_label("split") is None
        before = rank.dag.work
        with patch.object(
            band, "_label", side_effect=AssertionError("repeated search")
        ):
            assert band.first_label("split") is None
        assert rank.dag.work == before + 1
        band.close()
        assert rank.dag.ledger.nodes == baseline
        with pytest.raises(ValueError, match="closed"):
            band.first_label("split")
