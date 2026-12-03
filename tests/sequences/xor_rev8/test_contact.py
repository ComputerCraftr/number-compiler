"""Literal controls for source-bound tripling contacts."""

from __future__ import annotations

from itertools import product

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8 import contact
from number_compiler.sequences.xor_rev8.contact import ContactSource, issue_contact


def _seed(width: int, moving: int, stations: tuple[int, ...]) -> int:
    digits = [0] * width
    digits[-1] = 1
    digits[-1 - moving] = 6
    for station in stations:
        digits[-1 - station] = 1
    return sum(digit << (3 * index) for index, digit in enumerate(digits))


def _step(value: int, multiplier: int = 3) -> int:
    return value ^ multiplier * int(format(value, "o")[::-1], 8)


def _source(seed: int, index: int) -> tuple[ContactSource | None, ResourceLedger]:
    ledger = ResourceLedger()
    scratch = ledger.register("octal-contact-test", "temporary_work")
    return issue_contact(seed, index, ledger, scratch), ledger


def test_generated_contexts_match_the_independent_full_five_digit_domain(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seen: list[tuple[int, ...]] = []
    check = contact._check_local_window  # pyright: ignore[reportPrivateUsage]

    def record(digits: tuple[int, ...], ledger: ResourceLedger) -> None:
        seen.append(digits)
        check(digits, ledger)

    monkeypatch.setattr(contact, "_check_local_window", record)
    ledger = ResourceLedger()
    contact._check_local_laws(ledger)  # pyright: ignore[reportPrivateUsage]
    expected: set[tuple[int, ...]] = set()
    for digits in product((0, 1, 6, 7), repeat=5):
        stations = [i for i, digit in enumerate(digits) if digit & 1]
        if sum(digit >= 6 for digit in digits) <= 1 and all(
            right - left >= 4
            for left, right in zip(stations, stations[1:], strict=False)
        ):
            expected.add(digits)
    assert len(seen) == len(set(seen)) == len(expected) == 42
    assert set(seen) == expected
    assert ledger.counters["xor_rev8_contact_local_laws"] == 42


def test_all_gap_parities_restore_the_station_and_advance_the_packet() -> None:
    for gap in range(257):
        width, moving = 4 * gap + 120, 8
        station = moving + gap + 1
        target = gap + 4 + (gap % 2)
        seed = _seed(width, moving, (station,))
        source, ledger = _source(seed, target)
        assert source is not None
        value = seed
        for _ in range(target):
            value = _step(value)
        word = format(value, "o")[::-1]
        assert len(word) == width + target // 2
        assert source.bit_length(target) == value.bit_length()
        for start in (0, moving + target - 3, len(word) - station - 4, len(word) - 4):
            expected = word[start : start + 12].ljust(12, "0")
            assert source.band(target, start, 12, ledger) == tuple(map(int, expected))
        assert ledger.counters["xor_rev8_contact_local_laws"] == 42


def test_odd_and_even_ticks_feed_second_and_third_station() -> None:
    width, moving = 260, 8
    stations = (13, 27, 41)
    seed = _seed(width, moving, stations)
    source, ledger = _source(seed, 50)
    assert source is not None
    value = seed
    for tick in range(51):
        word = format(value, "o")[::-1]
        assert source.bit_length(tick) == value.bit_length()
        for start in (0, 12, 26, 40, len(word) // 2, len(word) - 16):
            expected = word[start : start + 16].ljust(16, "0")
            assert source.band(tick, start, 16, ledger) == tuple(map(int, expected))
        value = _step(value)


def test_protected_read_uses_the_occupied_prefix_under_a_tight_budget() -> None:
    seed = _seed(640, 8, (20, 41, 53))
    ledger = ResourceLedger(max_nodes=408)
    scratch = ledger.register("octal-contact-test", "temporary_work")
    source = issue_contact(seed, 92, ledger, scratch)
    assert source is not None
    assert ledger.counters["xor_rev8_contact_source_digits"] == 54
    value = seed
    for tick in range(93):
        if tick in (90, 91, 92):
            word = format(value, "o")[::-1].ljust(700, "0")
            band = source.band(tick, 0, 700, ledger)
            assert band == tuple(map(int, word))
        value = _step(value)
    assert issue_contact(seed | 1, 92, ledger, scratch) is None
    assert ledger.counters["xor_rev8_contact_source_digits"] == 54
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    "seed",
    [
        _seed(120, 8, ()),
        _seed(120, 3, (15,)),
        _seed(120, 8, (15, 18)),
        _seed(120, 8, (15,)) ^ (2 << (3 * 100)),
        _seed(120, 8, (15,)) ^ (6 << (3 * 50)),
    ],
)
def test_changed_source_or_close_station_is_refused(seed: int) -> None:
    source, _ = _source(seed, 4)
    assert source is None


def test_physical_frame_and_multiplier_two_require_their_own_guards() -> None:
    seed = _seed(100, 8, (17,))
    unsafe_initial = _seed(100, 8, (49,))
    source, _ = _source(unsafe_initial, 10)
    assert source is None
    source, _ = _source(seed, 80)
    assert source is None
    source, ledger = _source(seed, 8)
    assert source is not None
    doubled = seed
    for _ in range(8):
        doubled = _step(doubled, 2)
    word = format(doubled, "o")[::-1].ljust(128, "0")
    assert source.band(8, 0, 104, ledger) != tuple(map(int, word[:104]))
    with pytest.raises(ValueError, match="physical frame"):
        source.band(80, 0, 1, ledger)


def test_multiple_ordered_movers_and_minimum_station_spacing_match_physical_rows() -> (
    None
):
    width = 320
    movers = (5, 10, 17)
    stations = (25, 29, 33, 48)
    seed = _seed(width, movers[0], stations)
    for moving in movers[1:]:
        seed |= 6 << (3 * (width - 1 - moving))
    source, ledger = _source(seed, 80)
    assert source is not None
    assert source.movers == movers
    value = seed
    for tick in range(81):
        literal = format(value, "o")[::-1]
        assert source.bit_length(tick) == value.bit_length()
        for start in (0, 4, 25, 29, 48, len(literal) - 50, len(literal) - 1):
            expected = literal[start : start + 12].ljust(12, "0")
            assert source.band(tick, start, 12, ledger) == tuple(map(int, expected))
        value = _step(value)
    assert ledger.counters["xor_rev8_contact_local_laws"] == 42


def test_overlapping_movers_and_dense_stations_refuse() -> None:
    width = 160
    stations = (35, 39)
    seed = _seed(width, 5, stations) | (6 << (3 * (width - 1 - 9)))
    source, _ = _source(seed, 32)
    assert source is None
    seed = _seed(width, 5, (35, 38))
    source, _ = _source(seed, 32)
    assert source is None


def test_regular_station_receipt_preserves_literal_bands() -> None:
    stations = (19, 26, 33, 40, 47, 54, 61, 68)
    seed = _seed(360, 8, stations)
    source, ledger = _source(seed, 48)
    assert source is not None
    assert isinstance(source.stations, range)
    assert tuple(source.stations) == stations
    value = seed
    for tick in range(49):
        expected = format(value, "o")[::-1].ljust(400, "0")
        assert source.band(tick, 10, 48, ledger) == tuple(map(int, expected[10:58]))
        value = _step(value)
    irregular, _ = _source(_seed(360, 8, (*stations[:-1], stations[-1] + 1)), 48)
    assert irregular is not None
    assert isinstance(irregular.stations, tuple)
