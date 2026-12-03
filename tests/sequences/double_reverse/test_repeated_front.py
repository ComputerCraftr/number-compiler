"""Ordered repeated station actions and their physical carry frames."""

from __future__ import annotations

from collections.abc import Callable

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
@pytest.mark.parametrize("pitch", (17, 18))
@pytest.mark.parametrize("rotation", (0, 1, 4, 7))
def test_closed_station_action_matches_literal_rows(
    cell: Callable[[int, int, int], int], station: bytes, pitch: int, rotation: int
) -> None:
    staircase = bytes((9, 8, 7, 6, 5, 4, 3, 2, 1, 0))
    raw = bytearray([3] * (32 + 11 * pitch + 240))
    raw[:10] = staircase[rotation:] + staircase[:rotation]
    for index in range(12):
        start = 32 + index * pitch
        raw[start : start + len(station)] = station
    ledger = ResourceLedger(max_nodes=100_000)
    owner = ledger.register("repeated-front-test", "temporary_work")
    law = PaddedFrontLaw(cell, station)
    receipt = law.issue(raw, 0, len(raw), ledger, owner)
    assert receipt is not None and receipt.repeated is not None
    original = bytes(raw)
    for pairs in range((32 + 11 * pitch) // 2 + 30):
        start = 2 * pairs
        assert law.read(receipt, pairs, start, 25, ledger) == tuple(raw[:25])
        raw = bytearray(
            cell(a, b, c) for a, b, c in zip(raw, raw[1:], raw[2:], strict=False)
        )
    mutated = bytearray(original)
    mutated[32 + 4 * pitch] = 2
    assert law.issue(mutated, 0, len(mutated), ledger, owner) is None
