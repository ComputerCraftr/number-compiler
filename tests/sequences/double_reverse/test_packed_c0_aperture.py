"""Independent literal checks of the source-bound packed C0 aperture."""

from __future__ import annotations

import sys
from itertools import product
from random import Random

import pytest

from number_compiler.arithmetic.automata.bounded_return import (
    SuffixReturnRefused,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse import packed_c0_aperture as packed
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    c0_pointed_aperture,
)
from number_compiler.sequences.double_reverse.packed_c0_aperture import (
    issue_packed_c0_aperture,
)
from number_compiler.sequences.double_reverse.parent_relative_rails import (
    reflected_parent_ports,
)
from number_compiler.sequences.double_reverse.suffix_return_miter import (
    check_suffix_return,
)
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    PHYSICAL_GROWTH_CYCLES,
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
        supports = tuple(
            tuple(digit for digit in range(10) if mask & (1 << digit)) for mask in masks
        )
        expected = 0
        for left, center, right in product(*supports):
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


def _check_early_marker(rows: dict[int, str]) -> None:
    def marker(tick: int) -> tuple[int, int]:
        return int(rows[tick][79]), int(rows[tick][84])

    assert marker(1328) == (6, 6)
    assert [marker(t) for t in range(1904, 3633, 576)] == [
        (6, 0),
        (8, 8),
        (6, 2),
        (6, 0),
    ]
    assert rows[1904][:84] == rows[3056][:84]
    assert [marker(t) for t in range(9968, 11697, 576)] == [
        (6, 2),
        (6, 0),
        (8, 8),
        (6, 2),
    ]
    # The same authentic marker one cycle earlier still has a transient seam.
    assert marker(8240) == marker(9968)
    assert rows[8240][:392] == rows[9968][:392]
    assert rows[8240][392] != rows[9968][392]
    assert rows[8240][413:416] != rows[9968][413:416]


def _check_successor_seam(rows: dict[int, str]) -> None:
    # A foreign physical source can even agree on the two current carry ports.
    # Change the high digit 360 columns from the leading edge, inside the
    # future cone but outside both the 96-digit marker inlet and current cut.
    here = rows[9967]
    replacement = str((int(here[-361]) + 5) % 10)
    altered = here[:-361] + replacement + here[-360:]
    assert altered[:425] == here[:425]
    assert altered[-415:-413] == here[-415:-413]
    for delta in range(1, 578):
        altered = str(2 * int(altered))[::-1]
        if delta in (1, 577):
            even = rows[9967 + delta]
            assert len(altered) == len(even) and altered[:96] == even[:96]
            if delta == 1:
                assert altered[413:416] == even[413:416]
        if delta == 576:
            actual = rows[10543]
            assert len(altered) == len(actual) and altered[:425] == actual[:425]
            assert (altered[-414:-416:-1], actual[-414:-416:-1]) == ("81", "45")


def test_first_cut_415_source_matches_literal_at_physical_tick_9967() -> None:
    old_limit = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(10000)
        rows = _literal_source(
            {
                1328,
                1904,
                2480,
                3056,
                3632,
                8240,
                9966,
                9967,
                9968,
                10004,
                10048,
                10436,
                10912,
                10542,
                10543,
                10544,
                11118,
                11119,
                11120,
                11694,
                11695,
                11696,
            }
        )
        literal = rows[9967]
        # Change the first reflected digit from 2 to 7. Doubling adds ten,
        # preserving its emitted digit and toggling the outgoing carry.
        changed = literal[:-414] + "7" + literal[-413:]
        following = str(2 * int(changed))[::-1]
        _check_successor_seam(rows)
    finally:
        sys.set_int_max_str_digits(old_limit)
    assert changed[:425] == literal[:425]
    assert len(following) == len(rows[9968])
    assert following[:414] == rows[9968][:414]
    assert (following[414], rows[9968][414]) == ("3", "2")
    assert (int(changed[-414] >= "5"), int(literal[-414] >= "5")) == (1, 0)
    _check_early_marker(rows)
    assert (rows[10004][324], rows[10436][324]) == ("7", "9")
    assert (rows[10048][414], rows[10912][414]) == ("5", "7")
    # The suffix repeats every 576 ticks but the paired high sheet does not.
    # Only the third return closes both observed ends.
    expected_ports = {
        9967: (4983, (2, 1), 0),
        10543: (5271, (4, 5), 0),
        11119: (5559, (7, 7), 1),
        11695: (5847, (2, 1), 0),
    }
    for tick, (width, high_pair, low_carry) in expected_ports.items():
        row = rows[tick]
        assert len(row) == width and row[:415] == literal[:415]
        assert tuple(map(int, (row[-414], row[-415]))) == high_pair
        assert int(high_pair[0] >= 5) == low_carry
        parent, image = rows[tick - 1], rows[tick + 1]
        assert reflected_parent_ports(
            int(parent[412]),
            int(parent[413]),
            int(parent[0] < "5"),
            int(parent[414] >= "5"),
            int(image[413]),
            int(image[414]),
            int(image[415]) % 2,
        ) == (*high_pair, low_carry)
        assert tuple(map(int, row[413:415])) == (8, 6)
        assert int(row[414] >= "5") == 1
        assert (row[-415:] == literal[-415:]) == (tick in (9967, 11695))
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


def test_even_marker_has_bounded_source_and_checked_three_sheet_return() -> None:
    """The all-inlet return owns the suffix, not the remote high-side seam."""
    ledger = ResourceLedger(max_nodes=10_000, max_cache_entries=20_000)
    inlet = c0_pointed_aperture(
        1,
        1908,
        94,
        max_steps=4096,
        max_state_bits=4096,
        ledger=ledger,
        retain_source=True,
    )
    assert inlet is not None
    assert (inlet.source_generation, inlet.source_width, inlet.phase_out) == (
        1904,
        952,
        0,
    )
    assert len(inlet.source_low) == 96
    assert inlet.prefix_steps <= 4096
    assert ledger.nodes == ledger.entries == 0

    literals = _literal_source({1904, 2048, 2192})
    assert inlet.source_low == bytes(map(int, literals[1904][:96]))
    markers = tuple(
        (int(literals[tick][79]), int(literals[tick][84]))
        for tick in (1904, 2048, 2192)
    )
    assert markers == ((6, 0), (8, 8), (6, 2))

    with pytest.raises(SuffixReturnRefused, match="splits"):
        check_suffix_return(
            ledger,
            inlet.source_low[:92],
            period=432,
            demand=85,
            max_states=32,
            max_edges=200_000,
            max_passes=5,
            max_cells=8 * 1024 * 1024,
        )
    assert ledger.nodes == ledger.entries == 0
    returned = check_suffix_return(
        ledger,
        inlet.source_low,
        period=432,
        demand=85,
        max_states=32,
        max_edges=200_000,
        max_passes=5,
        max_cells=8 * 1024 * 1024,
    )
    assert (returned.period, returned.projected_digits, returned.quiet_first) == (
        432,
        85,
        0,
    )
    assert 1 <= returned.passes <= 5
    assert returned.maximum_phase_states <= 32
    assert returned.edges <= 200_000 and returned.transfer_cells <= 8 * 1024 * 1024
    assert ledger.nodes == ledger.entries == 0

    # A 576-tick shift is four 144-tick strides, or one position in the
    # proved 432-tick lower-suffix cycle. C0 phase zero grows twice per four.
    phase_stride = 144
    assert 576 % returned.period == phase_stride
    assert markers[(576 // phase_stride) % len(markers)] == (8, 8)
    growth = PHYSICAL_GROWTH_CYCLES[inlet.phase_out]
    assert (sum(growth), inlet.source_width + (576 // 4) * sum(growth)) == (2, 1240)


def test_parent_selector_checks_physical_rotation_and_both_carries() -> None:
    # Place j at index 3, leaving the units digit to choose the width chart.
    for units, a, b, c, d in product((2, 8), *([range(10)] * 4)):
        parent = f"{units}{a}{b}{c}{d}71"
        current = str(2 * int(parent))
        image = str(2 * int(current[::-1]))[::-1]
        quiet = int(len(current) == len(parent))
        expected = int(current[2]), int(current[3]), int(current[2] >= "5")
        assert (
            reflected_parent_ports(
                a,
                b,
                quiet,
                int(c >= 5),
                int(image[2]),
                int(image[3]),
                int(image[4]) % 2,
            )
            == expected
        )


def test_parent_refuses_a_foreign_selector_and_invalid_residual() -> None:
    # Authenticated seam from the seed-1 tick 9967 literal control.
    with pytest.raises(ValueError, match="selector"):
        reflected_parent_ports(4, 6, 1, 1, 5, 2, 0)
    with pytest.raises(ValueError, match="selector"):
        reflected_parent_ports(4, 6, 1, 0, 6, 2, 0)
    with pytest.raises(ValueError, match="ordered carry"):
        reflected_parent_ports(4, 6, 1, 0, 5, 3, 0)
    with pytest.raises(ValueError, match="selector|ordered carry"):
        reflected_parent_ports(4, 6, 0, 0, 5, 2, 0)
    with pytest.raises(ValueError, match="invalid"):
        reflected_parent_ports(4, 6, 1, 0, 5, 2, 2)
