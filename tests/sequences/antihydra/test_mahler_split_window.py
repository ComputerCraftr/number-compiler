"""Split windows agree with source-issued finite actions."""

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)


def split_window_seeds(
    bits: int, depth: int, split: int, *, max_words: int, max_candidates: int
) -> tuple[int, ...]:
    return MahlerJointFutureAction.split_window_index(
        depth, split, max_words=max_words
    ).seeds(bits, max_candidates=max_candidates)


def test_split_windows_match_complete_source_guards() -> None:
    for bits in range(1, 8):
        for depth in range(bits, bits + 3):
            expected = tuple(
                seed
                for seed in range(1, 1 << bits)
                if not MahlerJointFutureAction.from_source_prefix(
                    seed, depth
                ).guard.empty
            )
            for split in range(1, bits + 1):
                assert (
                    split_window_seeds(
                        bits, depth, split, max_words=10000, max_candidates=10000
                    )
                    == expected
                )


def test_published_finite_counts_and_refusal() -> None:
    # The published 5,157 includes seed zero, which this positive API excludes.
    assert (
        len(split_window_seeds(20, 20, 10, max_words=10000, max_candidates=10000))
        == 5156
    )
    assert (
        len(split_window_seeds(32, 46, 22, max_words=500000, max_candidates=1000000))
        == 11906
    )
    with pytest.raises(BlockContextBudgetExceeded):
        split_window_seeds(20, 20, 10, max_words=1, max_candidates=10000)
    with pytest.raises(BlockContextBudgetExceeded):
        split_window_seeds(20, 20, 10, max_words=10000, max_candidates=0)
    with pytest.raises(ValueError):
        split_window_seeds(4, 3, 1, max_words=10, max_candidates=10)


def test_reusable_index_and_work_accounting() -> None:
    index = MahlerJointFutureAction.split_window_index(12, 6, max_words=1000)
    initial = index.retained_bytes
    for bits in (6, 9, 12, 6):
        result = index.seeds(bits, max_candidates=10000)
        assert result == split_window_seeds(
            bits, 12, 6, max_words=1000, max_candidates=10000
        )
        assert index.last_nodes > 0 and index.last_candidates >= len(result)
        assert index.retained_bytes == initial > 0


def test_mutated_index_geometry_and_sources_refuse() -> None:
    for field, value in (("depth", 11), ("split", 5), ("entries", ()), ("values", ())):
        index = MahlerJointFutureAction.split_window_index(12, 6, max_words=1000)
        setattr(index, field, value)
        with pytest.raises(ValueError, match="altered"):
            index.seeds(8, max_candidates=1000)


def test_strict_range_boundaries_and_query_refusal() -> None:
    index = MahlerJointFutureAction.split_window_index(3, 1, max_words=4)
    assert index.seeds(1, max_candidates=4) == (1,)
    with pytest.raises(BlockContextBudgetExceeded, match="range node"):
        index.seeds(3, max_candidates=8, max_nodes=0)
    assert index.last_nodes == 0
    assert index.seeds(3, max_candidates=8) == (1, 4, 5, 6)
    assert index.last_candidates == 5


@pytest.mark.parametrize(
    ("bits", "depth", "split"), ((6, 12, 6), (12, 12, 6), (32, 46, 23))
)
def test_flat_scan_matches_independent_guard_and_charges_inspections(
    bits: int, depth: int, split: int
) -> None:
    index = MahlerJointFutureAction.split_window_index(depth, split, max_words=100_000)
    actual = index.seeds(bits, max_candidates=100_000, max_nodes=1_000_000)
    scans = index.last_nodes
    assert scans >= index.last_candidates >= len(actual)
    assert all(
        not MahlerJointFutureAction.from_source_prefix(seed, depth).guard.empty
        for seed in actual[:: max(1, len(actual) // 32)]
    )
    assert index.seeds(bits, max_candidates=100_000, max_nodes=scans) == actual
    with pytest.raises(BlockContextBudgetExceeded, match="range node"):
        index.seeds(bits, max_candidates=100_000, max_nodes=scans - 1)
