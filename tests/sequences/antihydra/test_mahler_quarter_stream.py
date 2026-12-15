"""Cyclic row merging preserves sorted sums and all source pairs."""

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.antihydra.mahler_quarter_stream import cyclic_pair_stream


def test_cyclic_stream_wrap_and_multiplicity() -> None:
    left, right, modulus = (0, 3, 3, 9), (0, 1, 1, 4, 9), 10
    result = list(cyclic_pair_stream(left, right, modulus, max_heap=4, max_pairs=20))
    expected = sorted(
        ((a + b) % modulus, i, j)
        for i, a in enumerate(left)
        for j, b in enumerate(right)
    )
    assert result == expected


def test_cyclic_stream_guards_before_emission() -> None:
    with pytest.raises(BlockContextBudgetExceeded):
        next(cyclic_pair_stream((0, 1), (0, 1), 3, max_heap=1, max_pairs=4))
    with pytest.raises(ValueError):
        next(cyclic_pair_stream((0,), (1, 0), 3, max_heap=1, max_pairs=2))


def test_strict_splice_matches_complete_source_words() -> None:
    from number_compiler.sequences.antihydra.mahler_quarter_stream import (
        QuarterStats,
        quarter_half_stream,
    )
    from number_compiler.sequences.antihydra.mahler_split_window import (
        FiniteWord,
        finite_words,
    )

    for k in range(5):
        for m in range(5):
            left = finite_words(k, 10000)[0]
            right = finite_words(m, 10000)[0]
            stats = QuarterStats()
            result = list(
                quarter_half_stream(
                    left,
                    right,
                    k,
                    m,
                    101,
                    7,
                    max_heap=10000,
                    max_pairs=100000,
                    stats=stats,
                )
            )
            assert [key for key, _ in result] == sorted(key for key, _ in result)
            assert sorted(word for _, word in result) == sorted(
                FiniteWord(*word) for word in finite_words(k + m, 10000)[0]
            )
            assert stats.pairs == len(left) * len(right)
            assert stats.accepted == len(result)


def test_shifted_half_stream_counts_all_heap_work() -> None:
    from number_compiler.sequences.antihydra.mahler_quarter_stream import (
        QuarterStats,
        quarter_half_stream,
    )
    from number_compiler.sequences.antihydra.mahler_split_window import (
        finite_words,
    )

    left = finite_words(3, 100)[0]
    right = finite_words(4, 100)[0]
    expected = finite_words(7, 1000)[0]
    for shift in range(11):
        stats = QuarterStats()
        result = list(
            quarter_half_stream(
                left,
                right,
                3,
                4,
                11,
                7,
                max_heap=100,
                max_pairs=10000,
                stats=stats,
                key_shift=shift,
            )
        )
        assert [key for key, _ in result] == sorted(
            (7 * w.innovation + shift) % 11 for w in expected
        )
        assert stats.heap_pushes == stats.heap_pops == len(left) * len(right)


def test_active_window_and_wrap_match_independent_fractional_guard() -> None:
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.antihydra.mahler_quarter_count import (
        count_quarter_seeds,
    )

    ledger = ResourceLedger()
    for h in range(1, 13):
        for bits in range(1, min(h, 8) + 1):
            total = 0
            for x in range(1, 1 << bits):
                upper = 1
                for step in range(1, h + 1):
                    upper = min(1 << step, 3 * upper - ((x & 1) << step))
                    if upper <= 0:
                        break
                    x = (3 * x + 1) // 2
                else:
                    total += 1
            result = count_quarter_seeds(bits, h, ledger=ledger, max_work=1000000)
            assert result["positive_count"] == total
            assert result["peak_window"] <= result["window_capacity"]
            assert result["wrap_entries"] <= result["window_capacity"]
            assert ledger.nodes == ledger.entries == 0


def test_quarter_budget_includes_rejected_pairs_and_window() -> None:
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.antihydra.mahler_quarter_count import (
        count_quarter_seeds,
    )

    ledger = ResourceLedger()
    result = count_quarter_seeds(32, 46, ledger=ledger, max_work=1000000)
    assert (result["positive_count"], result["window_tests"]) == (11906, 18529)
    assert result["heap_pushes"] >= result["heap_pops"] == result["merged_pairs"]
    for bits, depth, limit in (
        (32, 46, result["charged_units"] - 1),
        (44, 62, 1000000),
    ):
        with pytest.raises(BlockContextBudgetExceeded):
            count_quarter_seeds(bits, depth, ledger=ledger, max_work=limit)
        assert ledger.nodes == ledger.entries == 0
