"""The segment must prove both survivor order and scalar admission cost."""

from contextlib import closing
from unittest.mock import patch

import pytest

from number_compiler.sequences.prime.coprime_rank import CoprimeRankDAG
from number_compiler.sequences.prime.phase_lane import SEGMENT_NODES
from tests.validation.runtime.prime_phase_lane_fixture import trial_receipt


class _Segment:
    def __init__(self, change: int | None = None) -> None:
        self.change = change

    def phase_lane_batch(
        self, previous: int, ceiling: int, count: int, limit: int
    ) -> object:
        response = trial_receipt(previous, ceiling, count, limit)
        if self.change is not None:
            p, n, w, b = response[0][1]
            response[0][1] = (
                (p + 2, n, w, b),
                (p, n + 1, w, b),
                (p, n, w + 1, b),
                (p, n, w, b + 1),
            )[self.change]
        return response


@pytest.mark.parametrize("change", range(4))
def test_segment_mutation_rejected_before_publication(change: int) -> None:
    with (
        closing(CoprimeRankDAG((2,))) as rank,
        patch(
            "number_compiler.sequences.prime.balanced_count.load_kernel",
            return_value=_Segment(change),
        ),
    ):
        owner = rank.ledger.register("test-segment", "scratch")
        initial = (rank.factor_source_identity(), rank.work, rank.ledger.nodes)
        with pytest.raises(ValueError, match="prime phase"):
            rank.advance_verified_segment(4096, 64, max_stages=100, scratch=owner)
        assert initial == (rank.factor_source_identity(), rank.work, rank.ledger.nodes)
        rank.ledger.mark_disposed(owner)


def test_checked_segment_exact_cost_and_resource_boundaries() -> None:
    with closing(CoprimeRankDAG((2,))) as expected:
        for _ in range(64):
            expected.advance_verified_phase_lane(4096, max_stages=65)
        factors, work, bits = (
            expected.primes,
            expected.work,
            expected.arithmetic_bit_work,
        )
    for dw, ds, dn in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)):
        with (
            closing(
                CoprimeRankDAG(
                    (2,), max_work=work - dw, max_states=SEGMENT_NODES + 65 - dn
                )
            ) as rank,
            patch(
                "number_compiler.sequences.prime.balanced_count.load_kernel",
                return_value=_Segment(),
            ),
        ):
            owner = rank.ledger.register("test-segment", "scratch")
            initial = (rank.factor_source_identity(), rank.work, rank.ledger.nodes)
            result = rank.advance_verified_segment(
                4096, 64, max_stages=65 - ds, scratch=owner
            )
            if dw or ds or dn:
                assert result is None
                assert initial == (
                    rank.factor_source_identity(),
                    rank.work,
                    rank.ledger.nodes,
                )
            else:
                assert result == factors[1:]
                assert (rank.primes, rank.work, rank.arithmetic_bit_work) == (
                    factors,
                    work,
                    bits,
                )
                assert rank.is_current_factor_source(rank.factor_source_identity())
                assert rank.validates_factor_source(initial[0])
            rank.ledger.mark_disposed(owner)
