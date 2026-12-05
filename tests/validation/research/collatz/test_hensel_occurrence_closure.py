"""Bounded successor closure from the direct U-squared image."""

import pytest

from devtools.experiments.collatz.hensel_occurrence import (
    CollatzHenselOccurrenceCarrier,
)
from devtools.verification import exact_oracle
from number_compiler.sequences.collatz.carry_boundary.pair import (
    accelerated_odd_collatz,
)


def _check_successors(seed: int) -> None:
    carrier = CollatzHenselOccurrenceCarrier()
    first = accelerated_odd_collatz(seed)
    second = accelerated_odd_collatz(first.target)
    occurrence = carrier.image_second(seed)
    assert occurrence.value == second.target
    value = second.target
    assert occurrence.h == 2
    for _ in range(8):
        expected = accelerated_odd_collatz(value)
        step = carrier.next_step(occurrence)
        assert step.target.a in (1, 2)
        assert step.target.h == occurrence.h + 1
        assert step.valuation == expected.valuation
        assert step.target.value == expected.target
        occurrence, value = step.target, expected.target


def test_odd_occurrence_boundaries_and_residue_classes() -> None:
    # Every odd residue mod 32, at the first, middle and last 16-bit blocks.
    with exact_oracle():
        for block in (0, 1024, 2047):
            for residue in range(1, 32, 2):
                _check_successors(32 * block + residue)


@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
@pytest.mark.parametrize("shard", range(16))
def test_all_odd_sixteen_bit_occurrences_eight_successors(shard: int) -> None:
    with exact_oracle():
        for seed in range(1 + 2 * shard, 1 << 16, 32):
            _check_successors(seed)
