"""Candidate-only checks for the derived comma decimal-round quotient."""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable
from dataclasses import replace
from typing import cast

import pytest

from devtools.experiments.comma import generate_control_witness as generator
from number_compiler.sequences.comma.boundary_chart import (
    UNIT_WEIGHT,
    BoundaryChart,
    ChartMove,
    chart_step,
)

round_close_candidate = cast(
    Callable[[int, BoundaryChart], generator.RoundClosure],
    object.__getattribute__(generator, "_round_close_candidate"),
)


def test_source_round_uses_canonical_chart_and_normalizes_phase() -> None:
    first = generator.decade_round_candidate(5, 3)
    assert first.kind == "continue"
    assert first.positions == 37
    assert first.terminal_chart == BoundaryChart("near", 9, 0, 3)
    assert first.successor == (6, 68)
    boundary, successor = generator.boundary_partial_round_candidate("Z", 7, 5)
    assert boundary.kind == "landmine"
    assert boundary.positions == 12
    assert successor is None
    near_boundary, near_successor = generator.boundary_partial_round_candidate(
        "N", 2, 10
    )
    assert near_boundary.kind == "continue"
    assert near_boundary.successor_chart == BoundaryChart("entry", 1, 1, 19)
    assert near_successor == (11, 19)


def test_cross_witness_checks_pre_cross_terminal_and_rejects_target() -> None:
    witness = round_close_candidate(5, BoundaryChart("entry", 1, 0, 3))
    target = witness.successor_chart
    assert target is not None
    assert target == BoundaryChart("entry", 1, 1, 68)

    def checked_cross(candidate: generator.RoundClosure) -> bool:
        terminal = candidate.terminal_chart
        successor = candidate.successor_chart
        return (
            candidate.kind == "continue"
            and successor is not None
            and chart_step(5, terminal).next_chart == successor
            and terminal.kind == "near"
            and terminal.leading == 9
            and successor.kind == "entry"
            and successor.leading == 1
            and successor.delta == terminal.delta + 1
        )

    assert checked_cross(witness)
    assert not checked_cross(replace(witness, terminal_chart=target))
    # The malformed terminal is itself an Entry; its canonical edge cannot
    # be the crossing edge which the witness claims to have just consumed.
    assert chart_step(5, target).next_chart != target


def test_short_power_catalog_factors_entry_germs() -> None:
    periods, entry_cases = generator.phase_factorization_profile()
    assert len(periods) == 17
    assert sum(periods.values()) == 116
    assert entry_cases == 6_454
    assert Counter(periods.values()) == {
        1: 6,
        2: 1,
        3: 2,
        6: 5,
        22: 2,
        28: 1,
    }


def test_round_rejects_non_decreasing_or_unexpected_seam(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def non_decreasing(_residue: int, chart: BoundaryChart) -> ChartMove:
        return ChartMove(chart, UNIT_WEIGHT)

    monkeypatch.setattr(generator, "chart_step", non_decreasing)
    with pytest.raises(AssertionError, match="measure failed"):
        generator.decade_round_candidate(5, 3)

    def wrong_seam(_residue: int, chart: BoundaryChart) -> ChartMove:
        return ChartMove(BoundaryChart("entry", 2, chart.delta + 1, 0), UNIT_WEIGHT)

    monkeypatch.setattr(generator, "chart_step", wrong_seam)
    with pytest.raises(AssertionError, match="unproved decimal seam"):
        generator.decade_round_candidate(5, 3)


def test_recorded_long_round_path_reaches_the_exact_fork() -> None:
    # These offsets are an independently recorded literal trajectory from
    # phase 42. They exercise every crossing on the 27-round witness.
    offsets = (
        68,
        13,
        2,
        57,
        20,
        46,
        25,
        80,
        19,
        37,
        9,
        17,
        29,
        47,
        24,
        25,
        36,
        17,
        40,
        68,
        60,
        90,
        58,
        40,
        9,
        16,
        10,
    )
    for index, offset in enumerate(offsets):
        phase = 42 + index
        candidate = generator.decade_round_candidate(phase, offset)
        if index + 1 < len(offsets):
            assert candidate.kind == "continue"
            assert candidate.successor == (phase + 1, offsets[index + 1])
        else:
            assert candidate.kind == "fork"
            assert candidate.fork_a == 5
            assert candidate.successor is None
