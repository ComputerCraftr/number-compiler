"""Physical staircase fronts transport ordered state through four stations."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler import DoubleReverseTermQuery, FiveReverseTermQuery, NumberCompiler
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _source(multiplier: int, stations: int) -> int:
    if multiplier == 2:
        start, station, gap, cap = "2433" + "3" * 346, "51666648", 250, "3371"
    else:
        start, station, gap, cap = "512966670" + "3" * 341, "84615", 254, "1"
    word = start + "9876543210" + "3" * 22
    word += (station + "3" * gap) * (stations - 1) + station + "3" * 80 + cap
    return int(word[::-1])


def _literal(seed: int, multiplier: int, pairs: int) -> tuple[str, int]:
    origin = 0
    for _ in range(pairs):
        before = str(seed)
        following = multiplier * int(before[::-1])
        origin += len(before) + 1 - len(str(following))
        seed = multiplier * int(str(following)[::-1])
    return str(seed)[::-1], origin


def _forbid(*args: object, **kwargs: object) -> Never:
    pytest.fail("checked multi-station front opened a physical row")


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("stations", (3, 4))
def test_physical_front_carries_into_later_stations(
    multiplier: int, stations: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    pitch = 258 if multiplier == 2 else 259
    seed = _source(multiplier, stations)
    fourth = 382 + pitch * (stations - 1)
    pairs = (fourth - 360) // 2 + 1
    row, origin = _literal(seed, multiplier, pairs)
    start = 350 + 2 * pairs - origin
    expected = tuple(map(int, row[start : start + 10]))
    query: DoubleReverseTermQuery | FiveReverseTermQuery
    if multiplier == 2:
        monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", _forbid)
        monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_window", _forbid)
        query = DoubleReverseTermQuery(2 * pairs, seed=seed, max_state_bits=10000)
    else:
        monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
        monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
        query = FiveReverseTermQuery(2 * pairs, seed=seed, max_state_bits=10000)
    term = NumberCompiler(shared_cache=False).project(query)
    assert term.read_digit_band(start, 10) == expected
    assert term.read_digit_band(start + 1, 8) == expected[1:9]
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.reflected_strip_work or ())
    assert work["front_band_hits"] == 2
    assert work["front_admissions"] == 1


@pytest.mark.parametrize("multiplier", (2, 5))
def test_mutated_third_station_uses_the_exact_bounded_fallback(multiplier: int) -> None:
    pitch = 258 if multiplier == 2 else 259
    word = list(str(_source(multiplier, 4))[::-1])
    third = 382 + 2 * pitch
    word[third + 2] = str((int(word[third + 2]) + 1) % 10)
    seed = int("".join(word)[::-1])
    pairs = 32
    row, origin = _literal(seed, multiplier, pairs)
    start = 350 + 2 * pairs - origin
    query_type = DoubleReverseTermQuery if multiplier == 2 else FiveReverseTermQuery
    query = query_type(2 * pairs, seed=seed, max_state_bits=10000)
    term = NumberCompiler(shared_cache=False).project(query)
    assert term.read_digit_band(start, 10) == tuple(map(int, row[start : start + 10]))
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.reflected_strip_work or ())
    assert "front_admissions" not in work


@pytest.mark.parametrize("multiplier", (2, 5))
def test_fifth_station_uses_the_exact_bounded_fallback(multiplier: int) -> None:
    seed = _source(multiplier, 5)
    row, origin = _literal(seed, multiplier, 12)
    start = 382 - origin
    query_type = DoubleReverseTermQuery if multiplier == 2 else FiveReverseTermQuery
    query = query_type(24, seed=seed, max_state_bits=10000)
    term = NumberCompiler(shared_cache=False).project(query)
    assert term.read_digit_band(start, 8) == tuple(map(int, row[start : start + 8]))
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.reflected_strip_work or ())
    assert "front_admissions" not in work
