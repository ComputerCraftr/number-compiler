"""Admission is a checked constant-size source fact, not a target replay."""

from dataclasses import replace

from number_compiler.sequences.double_reverse.c0_growing_source import (
    checked_seed1_growing_anchor,
)
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0PointedDemand,
    growing_edge_source_demand,
)


def test_growing_anchor_is_checked_and_reused() -> None:
    first = checked_seed1_growing_anchor()
    assert first is checked_seed1_growing_anchor()
    assert (first.tick, first.width, first.phase, first.edge) == (16, 8, 0, -4)
    assert first.digits == bytes((1, 7, 7, 8, 1, 5, 6, 8))
    assert first.peak_bits == 25


def test_growing_demand_checks_exact_projection_and_limits() -> None:
    demand = C0PointedDemand(1, 213, 0, 16, 25)
    assert growing_edge_source_demand(demand, 7) == replace(demand, generation=16)
    assert growing_edge_source_demand(replace(demand, generation=225, position=6), 1)
    for bad, count in (
        (replace(demand, seed=2), 1),
        (replace(demand, generation=214), 1),
        (replace(demand, position=6), 2),
        (replace(demand, max_steps=15), 1),
        (replace(demand, max_state_bits=24), 1),
        (demand, 0),
        (demand, True),
    ):
        assert growing_edge_source_demand(bad, count) is None
