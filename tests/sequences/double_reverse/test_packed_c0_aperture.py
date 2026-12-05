"""Independent literal checks of the source-bound packed C0 aperture."""

from __future__ import annotations

import sys
from random import Random

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse import packed_c0_aperture as packed
from number_compiler.sequences.double_reverse.packed_c0_aperture import (
    issue_packed_c0_aperture,
)
from tests.support.private_attributes import private_test_attribute


def _literal_g(left: int, center: int, right: int) -> int:
    remainder = left % 5
    carry = 0 if remainder < 2 else (int(center >= 5) if remainder == 2 else 1)
    return (4 * center + 2 * int(right >= 5) + carry) % 10


def test_masks_keep_each_center_digit_correlated() -> None:
    action = private_test_attribute(packed, "_action")
    assert callable(action)
    random = Random(1764)
    for _ in range(2500):
        masks = tuple(random.randrange(1, 1024) for _ in range(3))
        expected = 0
        for left in range(10):
            for center in range(10):
                for right in range(10):
                    if all(
                        mask & (1 << digit)
                        for mask, digit in zip(
                            masks, (left, center, right), strict=True
                        )
                    ):
                        expected |= 1 << _literal_g(left, center, right)
        assert action(*masks) == expected


def _literal_source(generations: set[int]) -> dict[int, str]:
    result: dict[int, str] = {}
    value = 1
    for generation in range(max(generations) + 1):
        text = str(value)
        if generation in generations:
            result[generation] = text[::-1]
        value = 2 * int(text[::-1])
    return result


def test_packed_frontier_matches_literal_growth_and_source_guards() -> None:
    generations = {9, 11, 13, 15, 21, 51, 101, 211, 1791}
    literal = _literal_source(generations)
    for generation in sorted(generations):
        ledger = ResourceLedger(10_000, 20_000)
        result = issue_packed_c0_aperture(
            1, generation, max_steps=4096, max_state_bits=8192, ledger=ledger
        )
        assert result is not None
        assert result.width == len(literal[generation])
        assert result.phase == (generation - 8) % 4
        assert all(
            result.digit(i) == int(digit)
            for i, digit in enumerate(literal[generation][: result.digit_count])
        )
        assert ledger.entries == ledger.nodes == 0
    ledger = ResourceLedger(10_000, 20_000)
    assert (
        issue_packed_c0_aperture(
            2, 101, max_steps=4096, max_state_bits=4096, ledger=ledger
        )
        is None
    )
    assert (
        issue_packed_c0_aperture(
            1, 10, max_steps=4096, max_state_bits=4096, ledger=ledger
        )
        is None
    )
    assert (
        issue_packed_c0_aperture(
            1, 9967, max_steps=1788, max_state_bits=4096, ledger=ledger
        )
        is None
    )
    assert (
        issue_packed_c0_aperture(
            1, 9967, max_steps=4096, max_state_bits=3875, ledger=ledger
        )
        is None
    )
    assert ledger.entries == ledger.nodes == 0


def test_first_cut_415_source_matches_literal_at_physical_tick_9967() -> None:
    old_limit = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(10000)
        literal = _literal_source({9967})[9967]
    finally:
        sys.set_int_max_str_digits(old_limit)
    ledger = ResourceLedger(10_000, 20_000)
    result = issue_packed_c0_aperture(
        1, 9967, max_steps=4096, max_state_bits=4096, ledger=ledger
    )
    assert result is not None
    assert (result.width, result.phase, result.digit_count) == (4983, 3, 448)
    assert result.digit(414) == 6
    assert tuple(result.digit(i) for i in range(448)) == tuple(map(int, literal[:448]))
    assert result.source_generation == 9
    assert result.physical_prefix_steps == 1789
    assert (result.quartet_sweeps, result.quiet_pairs) == (2489, 1)
    assert result.generation == 9 + 4 * result.quartet_sweeps + 2 * result.quiet_pairs
    assert result.mask_evaluations == 4_061_774
    assert result.charged_cells == 4_065_157
    assert result.live_payload_bits == 3904
    assert result.frontier_payload_bytes == 472
    assert result.frontier_object_bytes >= result.frontier_payload_bytes
    assert ledger.entries == ledger.nodes == 0
    with pytest.raises(IndexError):
        result.digit(448)


def test_refused_packed_point_retains_completed_work_and_peak(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse import packed_c0_aperture as packed

    ledger = ResourceLedger()
    all_digits = private_test_attribute(packed, "_ALL")
    assert isinstance(all_digits, int)

    def all_mask(*_args: object) -> int:
        return all_digits

    monkeypatch.setattr(packed, "_get", all_mask)
    for _ in range(2):
        assert (
            packed.issue_packed_c0_aperture(
                1, 9, max_steps=9, max_state_bits=4096, ledger=ledger
            )
            is None
        )
    counters = ledger.counters
    assert counters["double_reverse_c0_packed_cell_evaluations"] > 0
    assert counters["double_reverse_c0_packed_peak_live_bits"] == 3904
    assert counters["double_reverse_c0_packed_quartets"] == 0
    assert ledger.nodes == ledger.entries == 0
