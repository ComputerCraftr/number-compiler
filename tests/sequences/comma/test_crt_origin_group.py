"""The physical prefix can issue clock grouping without opening round recipes."""

from unittest.mock import patch

import pytest

from number_compiler.sequences.comma.arithmetic import comma_children
from number_compiler.sequences.comma.crt_origin_group import origin_group
from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.weighted_index_locator import ORIGIN_INDEX
from tests.sequences.comma.support.powered_index_access import lease


def _ignore(_: int) -> None:
    pass


def test_origin_group_rejects_a_different_physical_successor(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", raising=False)
    owner = RankFreeCommaTerm(1, shared_cache=False)
    reference = RankFreeCommaTerm(ORIGIN_INDEX, shared_cache=False)
    try:
        expected = reference.clock()
        owner.require_certified_public_prefix()
        with (
            lease(owner).checked_index() as source,
            patch.object(
                IndexedSourceCycle,
                "clock_round",
                side_effect=AssertionError("origin decoded a round recipe"),
            ),
        ):
            assert origin_group(source, _ignore, _ignore) == (
                expected["phase_cycles"],
                expected["phase_prefix_transitions"],
                expected["seam_steps"],
            )

            def wrong_successor(value: int) -> tuple[int, ...]:
                return tuple(child + 1 for child in comma_children(value))

            before = source.ledger.nodes
            with (
                patch(
                    "number_compiler.sequences.comma.crt_origin_group.comma_children",
                    side_effect=wrong_successor,
                ),
                pytest.raises(PermissionError, match="physical successor"),
            ):
                origin_group(source, _ignore, _ignore)
            assert source.ledger.nodes == before
    finally:
        reference.close()
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0
