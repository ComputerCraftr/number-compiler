"""A physical staircase signal composes through two double-reversal stations."""

from typing import Never

import pytest

from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.source_types import DoubleReverseSource
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)
from tests.support.private_attributes import private_test_attribute


def _physical_source(first: bool = True) -> int:
    station = "51666648"
    raw = (
        "2433"
        + "3" * 346
        + "9876543210"
        + "3" * 22
        + (station if first else "3" * 8)
        + "3" * 250
        + station
        + "3" * 80
        + "3371"
    )
    return int(raw[::-1])


def _physical_row(seed: int, pairs: int) -> tuple[str, int]:
    displacement = 0
    for _ in range(pairs):
        before = str(seed)
        odd = 2 * int(before[::-1])
        displacement += len(before) + 1 - len(str(odd))
        seed = 2 * int(str(odd)[::-1])
    return str(seed)[::-1], displacement


def _forbid(*args: object, **kwargs: object) -> Never:
    pytest.fail("a source-issued front opened the physical orbit")


@pytest.mark.parametrize(("pairs", "location"), ((12, 382), (143, 640)))
def test_two_station_front_reads_the_exact_physical_contact(
    pairs: int, location: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _physical_source()
    row, origin = _physical_row(seed, pairs)
    start = location - origin
    expected = tuple(map(int, row[start : start + 8]))
    assert expected == tuple(map(int, "11666648"))
    monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", _forbid)
    monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_window", _forbid)
    with DoubleReverseTerm(seed, 2 * pairs, max_state_bits=6000) as term:
        assert term.read_digit_band(start, 8) == expected
        assert term.digit(start + 1) == expected[1]
        work = term.resource_ledger.counters
        assert work["reflected_strip_front_band_hits"] == 1
        assert work["reflected_strip_front_digit_hits"] == 1
        source = private_test_attribute(term, "_source")
        assert isinstance(source, DoubleReverseSource)
        issued = source.open_staircase
        assert issued is not None
        stations = issued.front.stations
        object.__setattr__(issued.front, "stations", (stations[0], stations[1] + 1))
        try:
            with pytest.raises(ValueError, match="binding changed"):
                term.read_digit_band(start, 8)
        finally:
            object.__setattr__(issued.front, "stations", stations)


@pytest.mark.parametrize("first", (True, False))
def test_missing_port_or_cut_behind_front_uses_exact_fallback(first: bool) -> None:
    seed = _physical_source(first)
    row, origin = _physical_row(seed, 143)
    start = (634 if first else 640) - origin
    expected = tuple(map(int, row[start : start + 8]))
    if not first:
        assert expected == tuple(map(int, "13976648"))
    with DoubleReverseTerm(seed, 286, max_state_bits=6000) as term:
        assert term.read_digit_band(start, 8) == expected
        assert not term.resource_ledger.counters.get("reflected_strip_front_band_hits")


def test_guarded_front_preserves_original_endpoint_authority() -> None:
    seed, pairs = _physical_source(), 12
    row, origin = _physical_row(seed, pairs)
    start = 382 - origin
    with (
        DoubleReverseTerm(seed, 2 * pairs, max_state_bits=6000) as term,
        DoubleReverseTerm(seed, 2 * pairs, max_state_bits=6000) as foreign,
    ):
        assert term.read_digit_band(start, 8) == tuple(map(int, row[start : start + 8]))
        assert term.resource_ledger.counters["reflected_strip_front_band_hits"] == 1
        other_owner = foreign.source_adapter
        foreign_source = other_owner.image_source_for(other_owner.source)
        with pytest.raises(ValueError, match="foreign or malformed"):
            term.source_adapter.validate_source(foreign_source)
        assert term.materialize(max_bits=6000) == int(row[::-1])
        assert term.issued_completed_endpoint_root() == term.endpoint_root()
