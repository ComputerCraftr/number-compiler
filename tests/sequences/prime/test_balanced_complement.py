"""Independent physical controls for the selected complementary layout."""

from collections import Counter
from contextlib import closing
from math import lcm
from unittest.mock import patch

import pytest

from number_compiler.sequences.prime.select import PrimePrefixRank


def _layout(histogram: tuple[int, ...]) -> str:
    remaining = list(histogram)
    pairs = sorted(
        ((d, min(remaining[d - 1], remaining[14 - d])) for d in range(1, 15, 2)),
        key=lambda item: (-item[1], item[0]),
    )
    for digit, count in pairs:
        remaining[digit - 1] -= count
        remaining[14 - digit] -= count
    runs = pairs + [(15, remaining[14])] + [(15 - d, n) for d, n in pairs]
    runs += [(d, remaining[d - 1]) for d in range(14, 0, -1)]
    return "".join(format(d, "x") * n for d, n in reversed(runs))


def _matrix(word: str) -> tuple[int, int, int, int]:
    a, b, c, d = 1, 0, 0, 1
    for x in word:
        a, b, c, d = (a * int(x, 16) + b) % 25, a, (c * int(x, 16) + d) % 25, c
    return a, b, c, d


def _literal(
    prime: int, histogram: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, int, int, int], str]:
    word = format(prime * int(_layout(histogram), 16), "x")
    counts = Counter(word)
    return tuple(counts[format(i, "x")] for i in range(16)), _matrix(word), word


def _source() -> PrimePrefixRank:
    return PrimePrefixRank(max_states=100_000, max_work=1_000_000, max_stages=4096)


@pytest.mark.parametrize("prime", [7, 11, 13, 241])
def test_first_complementary_matches_literal_physical_order(prime: int) -> None:
    width = (prime.bit_length() + 3) // 4
    histogram = tuple(2 * width + i % 7 for i in range(15))
    counts, matrix, _ = _literal(prime, histogram)
    with closing(_source()) as rank:
        with rank.balanced_valley(histogram, prime - 1, prime, width) as band:
            assert band.first_label() == prime
            with patch.object(
                band, "_label", side_effect=AssertionError("label reacquired")
            ):
                readout = band.first_complementary()
            assert readout is not None
            assert (readout.prime, readout.histogram, readout.matrix_mod25) == (
                prime,
                counts,
                matrix,
            )
            assert rank.dag.factor_count == 1


def test_complementary_layout_is_not_the_valley_row() -> None:
    histogram = (2,) * 15
    _, _, word = _literal(7, histogram)
    assert word == "efdecdbcab9a88ff10213243546577"
    with closing(_source()) as rank:
        with rank.balanced_valley(histogram, 5, 7, 1) as band:
            readout = band.first_complementary()
            assert readout is not None
            assert readout.histogram[1:] != band.endpoint()
    assert (
        format(7 * int("fedcba9876543210123456789abcdef", 16), "x")
        == "6f8091a2b3c4d5e707f6e5d4c3b2a189"
    )


def test_empty_and_stale_source_refuse_or_return_none() -> None:
    with closing(_source()) as rank:
        with rank.balanced_valley((0,) * 15, 5, 5, 0) as band:
            assert band.first_complementary() is None
        with rank.balanced_valley((2,) * 15, 5, 7, 1) as band:
            assert band.first_complementary("split") is None
            rank.dag.append_consecutive_factor(3)
            with pytest.raises(ValueError, match="changed"):
                band.first_complementary()


def test_branch_source_and_scratch_budget() -> None:
    histogram = tuple(range(4, 19))
    with closing(_source()) as rank:
        with rank.balanced_valley(histogram, 10, 13, 1) as band:
            for branch, prime in (("inert", 11), ("split", 13)):
                readout = (
                    band.first_complementary("inert")
                    if branch == "inert"
                    else band.first_complementary("split")
                )
                assert readout is not None
                counts, matrix, _ = _literal(prime, histogram)
                assert (readout.prime, readout.histogram, readout.matrix_mod25) == (
                    prime,
                    counts,
                    matrix,
                )
    with closing(
        PrimePrefixRank(max_states=100, max_work=1_000_000, max_stages=4096)
    ) as rank:
        with rank.balanced_valley((2,) * 15, 5, 7, 1) as band:
            before = rank.dag.ledger.nodes
            with pytest.raises(ValueError, match="state budget"):
                band.first_complementary()
            assert rank.dag.ledger.nodes == before


def _common_period() -> int:
    periods: list[int] = []
    for digit in "0123456789abcdef":
        word = digit
        while _matrix(word) != (1, 0, 0, 1):
            word += digit
            assert len(word) <= 100
        periods.append(len(word))
    return lcm(*periods)


def test_huge_runs_power_actual_emitted_digits() -> None:
    huge = 10**60
    period = _common_period()
    small = 10 + (huge - 10) % period
    h1, m1, _ = _literal(7, (small,) * 15)
    h2, m2, _ = _literal(7, (small + period,) * 15)
    assert m1 == m2
    scale = (huge - small) // period
    expected = tuple(a + scale * (b - a) for a, b in zip(h1, h2, strict=True))
    with closing(_source()) as rank:
        with rank.balanced_valley((huge,) * 15, 5, 7, 1) as band:
            before = rank.dag.work
            readout = band.first_complementary()
            assert readout is not None
            assert readout.histogram == expected and readout.matrix_mod25 == m1
            assert readout.powered_positions > 14 * huge
            assert readout.carry_updates < 100
            assert rank.dag.work - before < 5000
