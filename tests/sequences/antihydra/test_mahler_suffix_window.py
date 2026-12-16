"""Check the sparse suffix join against exact guards and the older split bank."""

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)
from number_compiler.sequences.antihydra.mahler_suffix_window import suffix_range


@pytest.mark.parametrize(
    "bits,depth", [(3, 16), (6, 17), (10, 20), (14, 24), (18, 32), (20, 39)]
)
def test_fractional_splice_wrap_and_seed_endpoints(bits: int, depth: int) -> None:
    result = suffix_range(bits, depth, limit=1_000_000, outputs=1 << bits)
    reference = MahlerJointFutureAction.split_window_index(
        depth, depth // 2, max_words=10000
    )
    expected = (
        reference.seeds(bits, max_candidates=1 << bits)
        if bits >= depth // 2
        else tuple(
            seed
            for seed in range(1, 1 << bits)
            if not MahlerJointFutureAction.from_source_prefix(seed, depth).guard.empty
        )
    )
    assert result.seeds == expected
    assert result.last_candidates == len(expected) + 1
    assert 0 not in result.seeds and 1 << bits not in result.seeds


def test_work_and_list_capacity_are_independent() -> None:
    result = suffix_range(22, 36, limit=1_000_000, outputs=100_000)
    work = result.setup_branches + result.last_nodes
    count = len(result.seeds)
    assert count > 0
    assert suffix_range(22, 36, limit=work, outputs=count) == result
    with pytest.raises(BlockContextBudgetExceeded, match="range node"):
        suffix_range(22, 36, limit=work - 1, outputs=count)
    with pytest.raises(BlockContextBudgetExceeded, match="output"):
        suffix_range(22, 36, limit=work, outputs=count - 1)


def test_count_only_shares_join_and_charges_exact_boundary() -> None:
    full = suffix_range(22, 36, limit=1_000_000, outputs=100_000)
    work = full.setup_branches + full.last_nodes
    count = suffix_range(22, 36, limit=work, outputs=0, count_only=True)
    assert count.seeds == ()
    assert count.positive_count == len(full.seeds)
    assert (count.setup_branches, count.last_nodes, count.last_candidates) == (
        full.setup_branches,
        full.last_nodes,
        full.last_candidates,
    )
    with pytest.raises(BlockContextBudgetExceeded):
        suffix_range(22, 36, limit=work - 1, outputs=0, count_only=True)
