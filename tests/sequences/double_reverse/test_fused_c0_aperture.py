"""Exact four-tick fused responses and bounded source issuance."""

from __future__ import annotations

import sys
from collections.abc import Callable
from random import Random
from typing import cast

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse import packed_c0_aperture as packed
from number_compiler.sequences.double_reverse.packed_c0_aperture import (
    issue_packed_c0_aperture,
)
from tests.support.private_attributes import private_test_attribute


def test_fused_four_tick_action_matches_masked_sweeps() -> None:
    get = cast(
        Callable[[bytearray, int, int, int], int],
        private_test_attribute(packed, "_get"),
    )
    set_cell = cast(
        Callable[[bytearray, int, int], None], private_test_attribute(packed, "_set")
    )
    quartet = cast(
        Callable[[bytearray, int, int], int], private_test_attribute(packed, "_quartet")
    )
    table = cast(
        Callable[[], bytearray], private_test_attribute(packed, "_fused_table")
    )()
    fused = cast(
        Callable[[bytearray, int, int, bytearray, int, int, list[int], int, int], int],
        private_test_attribute(packed, "_fused_quartet"),
    )
    random = Random(61493)
    cells = 64
    for width in (5, 9, 30, 64, 81):
        for _ in range(15):
            frontier = bytearray(cells // 2 + 24)
            for slot in range(6):
                start = cells // 2 + 4 * slot
                frontier[start : start + 2] = b"\xff\xff"
            masks = [1 << random.randrange(10) for _ in range(min(width, cells))]
            masks[0] = 1 << 2
            if width >= cells:
                for j in range(50, cells):
                    masks[j] = 1023
            # Include an admitted partial threshold alternative, not just
            # singleton and fully unknown cells.
            masks[2] = 0b11111
            for j, value in enumerate(masks):
                set_cell(frontier, j, value)
            expected = frontier.copy()
            actual = frontier.copy()
            quartet(expected, width, cells)
            active = max(j for j, value in enumerate(masks) if value != 1023)
            fused(actual, width, cells, table, active, 1, [0, 0], 0, 10_000)
            assert tuple(
                get(actual, j, width + 2, cells) for j in range(min(width + 2, cells))
            ) == tuple(
                get(expected, j, width + 2, cells) for j in range(min(width + 2, cells))
            )


def test_fused_source_matches_both_full_anchor_suffixes() -> None:
    old = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(10_000)
        values: dict[int, str] = {}
        number = 1
        for generation in range(9968):
            source = str(number)
            if generation in (8710, 9967):
                values[generation] = source[::-1]
            number = 2 * int(source[::-1])
    finally:
        sys.set_int_max_str_digits(old)
    acquisitions: list[int] = []
    for generation, width, phase, required in (
        (8710, 4355, 2, 434),
        (9967, 4983, 3, 425),
    ):
        ledger = ResourceLedger(10_000, 20_000)
        result = issue_packed_c0_aperture(
            1,
            generation,
            max_steps=4096,
            max_state_bits=4096,
            ledger=ledger,
            fused=True,
        )
        assert result is not None
        assert (result.width, result.phase, result.source_generation) == (
            width,
            phase,
            9,
        )
        assert result.digit_count >= required
        assert tuple(result.digit(i) for i in range(result.digit_count)) == tuple(
            map(int, values[generation][: result.digit_count])
        )
        assert result.action_setup_operations == 81_000
        assert result.action_workspace_bytes >= 21_000
        assert result.live_payload_bits <= 4096
        assert result.charged_cells <= 8 * 1024 * 1024
        assert ledger.peak_nodes <= 10_000 and ledger.nodes == ledger.entries == 0
        acquisitions.append(result.charged_cells)
    assert sum(acquisitions) < 4_250_000


def test_fused_budget_refusal_keeps_exact_source_and_action_limits(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger(10_000, 20_000)
    baseline = issue_packed_c0_aperture(
        1, 100, max_steps=4096, max_state_bits=4096, ledger=ledger, fused=True
    )
    assert baseline is not None
    assert (
        issue_packed_c0_aperture(
            1,
            100,
            max_steps=4096,
            max_state_bits=4096,
            ledger=ledger,
            fused=True,
            max_cells=baseline.charged_cells - 1,
        )
        is None
    )
    assert ledger.nodes == ledger.entries == 0

    def forbidden() -> bytearray:
        raise AssertionError("source created a table past the preflight budget")

    monkeypatch.setattr(packed, "_fused_table", forbidden)
    assert (
        issue_packed_c0_aperture(
            1,
            100,
            max_steps=4096,
            max_state_bits=4096,
            ledger=ledger,
            fused=True,
            max_cells=81_023,
        )
        is None
    )
    assert (
        issue_packed_c0_aperture(
            2, 100, max_steps=4096, max_state_bits=4096, ledger=ledger, fused=True
        )
        is None
    )
    with pytest.raises(ValueError, match="cell budget"):
        issue_packed_c0_aperture(
            1,
            100,
            max_steps=4096,
            max_state_bits=4096,
            ledger=ledger,
            fused=True,
            max_cells=8 * 1024 * 1024 + 1,
        )
    assert ledger.nodes == ledger.entries == 0
