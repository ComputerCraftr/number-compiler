"""Shared HashLife primitive-cache behavior across sequence families."""

from collections.abc import Callable

import pytest

from number_compiler.sequences.collatz.execution.block_power import PoweredCollatzTerm
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


@pytest.mark.parametrize(
    ("term", "coordinate"),
    (
        (lambda: ReverseAddPoweredTerm(196, 32), 3),
        (lambda: PoweredCollatzTerm(27, 32), 0),
    ),
    ids=("reverse-add", "collatz"),
)
def test_query_eviction_does_not_replay_bounded_primitive_kernel(
    term: Callable[[], PoweredCollatzTerm | ReverseAddPoweredTerm],
    coordinate: int,
) -> None:
    powered = term()
    expected = powered.digit(coordinate)
    before = powered.metrics()
    powered.resource_ledger.evict_query_memos()
    assert powered.digit(coordinate) == expected
    after = powered.metrics()
    first_work = before.resource_work_counters
    later_work = after.resource_work_counters
    assert first_work["source_image_publications"] > 0
    assert (
        later_work["source_image_publications"]
        == first_work["source_image_publications"]
    )
    assert later_work.get("source_image_primitive_applications") == first_work.get(
        "source_image_primitive_applications"
    )
    assert after.temporal_parent_compositions == before.temporal_parent_compositions
