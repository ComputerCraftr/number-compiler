"""Finite rail screens agree with independently computed decimal rows."""

from collections.abc import Callable
from typing import cast

import pytest

from devtools.verification.rail_scanner import (
    MISSING,
    compare_shifted,
    period_ladder,
    scan_rails,
)

pytestmark = pytest.mark.validation


def literal(seed: int, ticks: int) -> list[str]:
    rows = [str(seed)]
    for _ in range(ticks):
        rows.append(str(2 * int(rows[-1][::-1])))
    return rows


@pytest.mark.parametrize("seed", [0, 1, 12, 37, 97, 196, 1050])
def test_both_rails_match_literal_decimal(seed: int) -> None:
    cuts = (1, 2, 7, 17)
    actual = scan_rails(seed, 50, cuts, max_digit_ops=5000, max_trace_bytes=1000)
    for t, row in enumerate(literal(seed, 50)):
        physical = tuple(map(int, row[::-1]))
        for cut in cuts:
            if cut > len(row):
                assert actual.near[cut][t] == actual.far[cut][t] == MISSING
            else:
                low, high = physical[cut - 1], physical[-cut]
                assert (actual.near[cut][t], actual.far[cut][t]) == (
                    (high, low) if t % 2 else (low, high)
                )


def test_period_and_shift_screens_count_only_existing_digits() -> None:
    a = scan_rails(12, 40, (1, 12), max_digit_ops=1000, max_trace_bytes=200)
    b = scan_rails(12, 45, (1,), max_digit_ops=1000, max_trace_bytes=200)
    same = compare_shifted(a, b, 1, 1, 0)
    assert same.compared == 41 and same.mismatches == 0
    missing = compare_shifted(a, b, 12, 1, 100)
    assert missing.compared == 0 and missing.first_tick is None
    screen = period_ladder(a, 12, "near", (1, 100))
    assert screen[1].compared == 0 and screen[1].observed_start is None
    assert screen[0].compared >= 0


def test_refuses_invalid_and_over_budget_inputs() -> None:
    with pytest.raises(ValueError, match="trace"):
        scan_rails(12, 10, (1,), max_digit_ops=100, max_trace_bytes=21)
    with pytest.raises(ValueError, match="digit-operation"):
        scan_rails(12, 10, (1,), max_digit_ops=2, max_trace_bytes=22)
    with pytest.raises(ValueError, match="distinct"):
        scan_rails(12, 1, (1, 1), max_digit_ops=100, max_trace_bytes=100)
    with pytest.raises(ValueError, match="positive"):
        period_ladder(
            scan_rails(1, 0, (1,), max_digit_ops=1, max_trace_bytes=2), 1, "near", (0,)
        )


def test_seed12_shift_early_screen_is_not_a_universal_transfer() -> None:
    seed12 = scan_rails(12, 300, (108,), max_digit_ops=1_000_000, max_trace_bytes=1000)
    seed1 = scan_rails(1, 1144, (109,), max_digit_ops=2_000_000, max_trace_bytes=3000)
    result = compare_shifted(seed12, seed1, 108, 109, 844)
    assert result.compared == 89
    assert result.mismatches == 70
    assert result.first_mismatch == 212


def test_optional_width_trace_and_exact_budget() -> None:
    from devtools.verification.rail_scanner import RailScan

    old = RailScan(1, 0, (1,), {1: b"\x01"}, {1: b"\x01"}, 1)
    assert old.widths is None
    with pytest.raises(ValueError, match="not recorded"):
        old.width_at(0)
    plain = scan_rails(12, 0, (1,), max_digit_ops=2, max_trace_bytes=2)
    assert plain.widths is None
    recorded = scan_rails(
        12, 0, (1,), max_digit_ops=2, max_trace_bytes=10, record_widths=True
    )
    assert recorded.widths is not None and len(recorded.widths) == 8
    assert recorded.width_at(0) == 2
    with pytest.raises(ValueError, match="trace"):
        scan_rails(12, 0, (1,), max_digit_ops=2, max_trace_bytes=9, record_widths=True)
    for invalid in (1, None, "yes"):
        with pytest.raises(ValueError, match="record_widths"):
            scan_rails(
                12,
                0,
                (1,),
                max_digit_ops=2,
                max_trace_bytes=10,
                record_widths=cast(bool, invalid),
            )
    for invalid_tick in (-1, 1, True):
        with pytest.raises(ValueError, match="tick"):
            recorded.width_at(invalid_tick)


def test_window_scan_preserves_rails_and_budget() -> None:
    from devtools.verification.rail_scanner import scan_rails_window

    full = scan_rails(37, 40, (1, 4), max_digit_ops=2000, max_trace_bytes=164)
    window = scan_rails_window(
        37, 30, 40, (1, 4), max_digit_ops=2000, max_trace_bytes=44
    )
    for cut in (1, 4):
        assert window.near[cut] == full.near[cut][30:41]
        assert window.far[cut] == full.far[cut][30:41]
    with pytest.raises(ValueError, match="trace"):
        scan_rails_window(37, 30, 40, (1, 4), max_digit_ops=2000, max_trace_bytes=43)
    with pytest.raises(ValueError, match="start"):
        scan_rails_window(37, 41, 40, (1,), max_digit_ops=2000, max_trace_bytes=10)


def test_packed_replay_matches_production_columns() -> None:
    from itertools import product

    from devtools.verification import rail_scanner
    from tests.support.private_attributes import private_test_attribute

    physical_next_rail_row = cast(
        Callable[[bytes], bytes], private_test_attribute(rail_scanner, "_physical_next")
    )

    from number_compiler.sequences.double_reverse.packed_c0_aperture import (
        reverse_double_digits,
    )

    for digits in product(range(10), repeat=4):
        expected = bytes(reverse_double_digits(digits)).rstrip(b"\x00") or b"\x00"
        assert physical_next_rail_row(bytes(digits)) == expected
