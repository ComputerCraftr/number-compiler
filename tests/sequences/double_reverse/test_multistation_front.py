"""Physical staircase fronts transport ordered state through guarded stations."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler import DoubleReverseTermQuery, FiveReverseTermQuery, NumberCompiler
from number_compiler.api.reversal_phase import project_selected_phase
from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
)
from number_compiler.arithmetic.automata.padded_front import PaddedFrontLaw
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.padded_collision import _g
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
    if stations >= 5:
        start += "3" * 256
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
@pytest.mark.parametrize("stations", (3, 4, 5, 6))
def test_physical_front_carries_into_later_stations(
    multiplier: int, stations: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    pitch = 258 if multiplier == 2 else 259
    seed = _source(multiplier, stations)
    front_start = 606 if stations >= 5 else 350
    last_station = front_start + 32 + pitch * (stations - 1)
    pairs = (last_station - front_start - 10) // 2 + 1
    row, origin = _literal(seed, multiplier, pairs)
    start = front_start + 2 * pairs - origin
    expected = tuple(map(int, row[start : start + 10]))
    query: DoubleReverseTermQuery | FiveReverseTermQuery
    if multiplier == 2:
        monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", _forbid)
        monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_window", _forbid)
        query = DoubleReverseTermQuery(2 * pairs, seed=seed, max_state_bits=15000)
    else:
        monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
        monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
        query = FiveReverseTermQuery(2 * pairs, seed=seed, max_state_bits=15000)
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
@pytest.mark.parametrize("count", (31, 32, 33, 258, 800))
def test_wide_front_band_keeps_order_across_background_and_stations(
    multiplier: int, count: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _source(multiplier, 6)
    pairs = 12
    row, origin = _literal(seed, multiplier, pairs)
    # The band starts inside the characteristic and crosses several stations.
    start = 606 + 2 * pairs - origin + 4
    expected = tuple(map(int, row[start : start + count]))
    assert len(expected) == count
    query: DoubleReverseTermQuery | FiveReverseTermQuery
    if multiplier == 2:
        monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", _forbid)
        monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_window", _forbid)
        query = DoubleReverseTermQuery(2 * pairs, seed=seed, max_state_bits=15000)
    else:
        monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
        monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
        query = FiveReverseTermQuery(2 * pairs, seed=seed, max_state_bits=15000)
    term = NumberCompiler(shared_cache=False).project(query)
    assert term.read_digit_band(start, count) == expected
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.reflected_strip_work or ())
    assert work["front_band_hits"] == 1
    assert work["front_admissions"] == 1


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("offset", (0, 7, 10, 31, 32, 35, 266, 270, 300))
def test_wide_front_band_clips_each_ordered_station(
    multiplier: int, offset: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _source(multiplier, 6)
    pairs = 12
    row, origin = _literal(seed, multiplier, pairs)
    start = 606 + 2 * pairs - origin + offset
    count = 258
    query: DoubleReverseTermQuery | FiveReverseTermQuery
    if multiplier == 2:
        monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", _forbid)
        monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_window", _forbid)
        query = DoubleReverseTermQuery(2 * pairs, seed=seed, max_state_bits=15000)
    else:
        monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
        monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
        query = FiveReverseTermQuery(2 * pairs, seed=seed, max_state_bits=15000)
    term = NumberCompiler(shared_cache=False).project(query)
    assert term.read_digit_band(start, count) == tuple(
        map(int, row[start : start + count])
    )
    metrics = term.execution_metrics()
    assert metrics is not None
    assert dict(metrics.construction.reflected_strip_work or ())["front_band_hits"] == 1


def test_five_front_requires_the_leading_port_for_selected_width() -> None:
    """An identical transported strip can have different physical births."""
    raw = list(str(_source(5, 3))[::-1])
    compiler = NumberCompiler(shared_cache=False)
    bands = []
    selected = []
    for leading in ("1", "2"):
        raw[-1] = leading
        seed = int("".join(raw)[::-1])
        term = compiler.project(
            FiveReverseTermQuery(32, seed=seed, max_state_bits=10000)
        )
        bands.append(term.read_digit_band(390, 10))
        metrics = term.execution_metrics()
        assert metrics is not None
        assert (
            dict(metrics.construction.reflected_strip_work or ())["front_band_hits"]
            == 1
        )

        query = FiveReverseTermQuery(2, seed=seed, max_state_bits=10000)
        response = project_selected_phase(
            query, LucasPhaseDemand(2, required=1), "width"
        )
        assert isinstance(response, SelectedWidth)
        value = seed
        widths = [len(str(value))]
        for _ in range(2):
            value = 5 * int(str(value)[::-1])
            widths.append(len(str(value)))
        assert response.residue_mod9 == (widths[2] - widths[1]) % 9
        selected.append(response.residue_mod9)

        later = project_selected_phase(
            FiveReverseTermQuery(4, seed=seed, max_state_bits=10000),
            LucasPhaseDemand(4, required=1),
            "width",
        )
        assert isinstance(later, SelectedWidth)
        assert later.residue_mod9 is None
        assert later.reason == "later selected width needs a closed source seam"
    assert bands[0] == bands[1]
    assert selected == [1, 0]


def test_six_station_front_charges_and_rolls_back_each_receiving_leg() -> None:
    raw = tuple(map(int, str(_source(2, 6))[::-1]))
    law = PaddedFrontLaw(_g, bytes((5, 1, 6, 6, 6, 6, 4, 8)))
    required = 32 + 48 * 6
    ledger = ResourceLedger(max_nodes=required - 1)
    owner = ledger.register("front-result", "temporary_work")
    with pytest.raises(BlockContextBudgetExceeded):
        law.issue(raw, 606, len(raw) - 4, ledger, owner)
    assert ledger.account_usage(owner) == (0, 0)
    assert ledger.nodes == ledger.entries == 0

    ledger = ResourceLedger(max_nodes=required)
    owner = ledger.register("front-result", "temporary_work")
    front = law.issue(raw, 606, len(raw) - 4, ledger, owner)
    assert front is not None and len(front.stations) == 6
    assert ledger.account_usage(owner) == (1, required)
    ledger.release(owner, entries=1, nodes=required)
    assert ledger.nodes == ledger.entries == 0

    corrupted = list(raw)
    corrupted[606 + 32 + 5 * 258 + 2] = 9
    assert law.issue(corrupted, 606, len(corrupted) - 4, ledger, owner) is None
    assert ledger.nodes == ledger.entries == 0
