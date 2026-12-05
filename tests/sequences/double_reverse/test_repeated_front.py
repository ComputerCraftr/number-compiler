"""Ordered repeated station actions and their physical carry frames."""

from __future__ import annotations

from collections.abc import Callable
from itertools import accumulate, cycle, islice

import pytest

from number_compiler.arithmetic.automata.padded_front import PaddedFrontLaw
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell
from number_compiler.sequences.five_reverse.padded_edge import five_padded_cell


def _double_cell(left: int, digit: int, right: int) -> int:
    return stencil_cell(right, digit, left)


@pytest.mark.parametrize(
    ("cell", "station"),
    (
        (_double_cell, bytes((5, 1, 6, 6, 6, 6, 4, 8))),
        (five_padded_cell, bytes((8, 4, 6, 1, 5))),
    ),
)
@pytest.mark.parametrize(
    "pitches",
    (
        (17,),
        (18,),
        (17, 18),
        (17, 129, 23),
        pytest.param((41, 259, 59, 37), marks=pytest.mark.exhaustive),
    ),
)
@pytest.mark.parametrize(
    "rotation",
    (
        0,
        1,
        pytest.param(4, marks=pytest.mark.exhaustive),
        pytest.param(7, marks=pytest.mark.exhaustive),
    ),
)
def test_closed_station_action_matches_literal_rows(
    cell: Callable[[int, int, int], int],
    station: bytes,
    pitches: tuple[int, ...],
    rotation: int,
) -> None:
    staircase = bytes((9, 8, 7, 6, 5, 4, 3, 2, 1, 0))
    starts = tuple(accumulate(islice(cycle(pitches), 17), initial=32))
    raw = bytearray([3] * (starts[-1] + 240))
    raw[:10] = staircase[rotation:] + staircase[:rotation]
    for start in starts:
        raw[start : start + len(station)] = station
    ledger = ResourceLedger(max_nodes=100_000)
    owner = ledger.register("repeated-front-test", "temporary_work")
    law = PaddedFrontLaw(cell, station)
    receipt = law.issue(raw, 0, len(raw), ledger, owner)
    assert receipt is not None and receipt.repeated is not None
    assert ledger.account_usage(owner) == (1, receipt.retained_nodes)
    if len(pitches) > 1:
        assert not isinstance(receipt.stations, tuple)
        assert receipt.retained_nodes < 32 + 48 * len(starts)
        assert all(receipt.stations[i] == start for i, start in enumerate(starts))
    original = bytes(raw)
    for pairs in range(starts[-1] // 2 + 30):
        start = 2 * pairs
        assert law.read(receipt, pairs, start, 25, ledger) == tuple(raw[:25])
        raw = bytearray(
            cell(a, b, c) for a, b, c in zip(raw, raw[1:], raw[2:], strict=False)
        )
    mutated = bytearray(original)
    mutated[starts[4]] = 2
    assert law.issue(mutated, 0, len(mutated), ledger, owner) is None

    # A shift of only the last station invalidates a repeated pitch word,
    # although the source still admits the checked irregular front.
    changed = bytearray(original)
    final = starts[-1]
    changed[final : final + len(station) + 1] = b"\x03" + station
    fallback = law.issue(changed, 0, len(changed), ledger, owner)
    assert fallback is not None and fallback.repeated is None
    assert law.read(fallback, 0, final, len(station) + 1, ledger) == tuple(
        b"\x03" + station
    )
