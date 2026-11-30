"""Finite independent OEIS controls for the physical Collatz clock."""

from __future__ import annotations

import pytest

from number_compiler.sequences.collatz.carry_boundary.pair import (
    accelerated_odd_collatz,
)
from number_compiler.sequences.collatz.execution.block_power import PoweredCollatzTerm
from tests.support.oeis import oeis_rows


def test_seed_27_ordinary_orbit_and_accelerated_odd_steps() -> None:
    rows = oeis_rows("A008884")
    assert tuple(index for index, _ in rows) == tuple(range(len(rows)))
    values = tuple(value for _, value in rows)
    assert values[:3] == (27, 82, 41)
    assert values[-1] == 1
    assert 1 not in values[:-1]

    # Each odd macro is one 3n+1 step followed by valuation halving steps.
    tick = 0
    while tick < len(values) - 1:
        if values[tick] % 2 == 0:
            assert values[tick + 1] == values[tick] // 2
            tick += 1
            continue
        step = accelerated_odd_collatz(values[tick])
        assert values[tick + 1] == 3 * values[tick] + 1
        for offset in range(1, step.valuation + 1):
            assert values[tick + offset + 1] == values[tick + offset] // 2
        tick += 1 + step.valuation
        assert tick < len(values)
        assert step.target == values[tick]

    # Exercise the actual physical term caller on both sides of macro and
    # first-cycle boundaries using the same independently supplied trajectory.
    for tick in (0, 1, 2, 3, 63, 64, 65, 109, 110, 111):
        term = PoweredCollatzTerm(values[0], tick)
        assert term.materialize(max_bits=values[tick].bit_length()) == values[tick]


@pytest.mark.parametrize("seed,expected_ticks", oeis_rows("A006577"))
def test_total_stopping_time_uses_ordinary_ticks(
    seed: int, expected_ticks: int
) -> None:
    value = seed
    ticks = 0
    while value != 1 and ticks <= expected_ticks:
        if value % 2 == 0:
            value //= 2
            ticks += 1
        else:
            step = accelerated_odd_collatz(value)
            value = step.target
            ticks += 1 + step.valuation
    assert value == 1
    assert ticks == expected_ticks
