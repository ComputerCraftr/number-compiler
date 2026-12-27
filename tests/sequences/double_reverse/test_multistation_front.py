"""Physical staircase fronts transport ordered state through guarded stations."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler import (
    DoubleReverseTermQuery,
    FiveReverseTermQuery,
    NumberCompiler,
    ProjectedNumberTerm,
)
from number_compiler.api.reversal_phase import project_selected_phase
from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
)
from number_compiler.arithmetic.automata.padded_front import PaddedFrontLaw
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)
from number_compiler.sequences.five_reverse.padded_edge import five_padded_cell
from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from tests.support.reflected_staircase import (
    literal_staircase_row,
    staircase_station_seed,
)


def _forbid(*args: object, **kwargs: object) -> Never:
    pytest.fail("checked multi-station front opened a physical row")


def front_term(
    seed: int, multiplier: int, pairs: int, monkeypatch: pytest.MonkeyPatch
) -> ProjectedNumberTerm:
    query: DoubleReverseTermQuery | FiveReverseTermQuery
    if multiplier == 2:
        monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", _forbid)
        monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_window", _forbid)
        query = DoubleReverseTermQuery(2 * pairs, seed=seed, max_state_bits=15000)
    else:
        monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
        monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
        query = FiveReverseTermQuery(2 * pairs, seed=seed, max_state_bits=15000)
    return NumberCompiler(shared_cache=False).project(query)


def _check_band_work(
    term: ProjectedNumberTerm, start: int, expected: tuple[int, ...]
) -> dict[str, int]:
    assert term.read_digit_band(start, len(expected)) == expected
    metrics = term.execution_metrics()
    assert metrics is not None
    return dict(metrics.construction.reflected_strip_work or ())


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("stations", (3, 4, 5, 6))
def test_physical_front_carries_into_later_stations(
    multiplier: int, stations: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    pitch = 258 if multiplier == 2 else 259
    seed = staircase_station_seed(multiplier, stations)
    front_start = 606 if stations >= 5 else 350
    last_station = front_start + 32 + pitch * (stations - 1)
    pairs = (last_station - front_start - 10) // 2 + 1
    row, origin = literal_staircase_row(seed, multiplier, pairs)
    start = front_start + 2 * pairs - origin
    expected = tuple(map(int, row[start : start + 10]))
    term = front_term(seed, multiplier, pairs, monkeypatch)
    assert term.read_digit_band(start, 10) == expected
    assert term.read_digit_band(start + 1, 8) == expected[1:9]
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.reflected_strip_work or ())
    assert work["front_band_hits"] == 2
    assert work["front_admissions"] == 1


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize(
    "stations,pitches,pairs,count",
    [(8, None, 12, 10), (14, (17, 23, 31, 42, 49, 68), 180, 24)],
    ids=["fixed-pitch", "irregular-graph"],
)
def test_repeated_front_reaches_the_physical_band_consumer(
    multiplier: int,
    monkeypatch: pytest.MonkeyPatch,
    stations: int,
    pitches: tuple[int, ...] | None,
    pairs: int,
    count: int,
) -> None:
    seed = staircase_station_seed(multiplier, stations, pitches=pitches)
    row, origin = literal_staircase_row(seed, multiplier, pairs)
    start = 606 + 2 * pairs - origin
    term = front_term(seed, multiplier, pairs, monkeypatch)
    expected = tuple(map(int, row[start : start + count]))
    work = _check_band_work(term, start, expected)
    assert work["front_admissions"] == 1
    assert work["front_band_hits"] == 1


@pytest.mark.parametrize("multiplier", (2, 5))
def test_mutated_third_station_uses_the_exact_bounded_fallback(multiplier: int) -> None:
    pitch = 258 if multiplier == 2 else 259
    word = list(str(staircase_station_seed(multiplier, 4))[::-1])
    third = 382 + 2 * pitch
    word[third + 2] = str((int(word[third + 2]) + 1) % 10)
    seed = int("".join(word)[::-1])
    pairs = 32
    row, origin = literal_staircase_row(seed, multiplier, pairs)
    start = 350 + 2 * pairs - origin
    query_type = DoubleReverseTermQuery if multiplier == 2 else FiveReverseTermQuery
    query = query_type(2 * pairs, seed=seed, max_state_bits=10000)
    term = NumberCompiler(shared_cache=False).project(query)
    expected = tuple(map(int, row[start : start + 10]))
    work = _check_band_work(term, start, expected)
    assert "front_admissions" not in work


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("count", (31, 32, 33, 258, 800))
def test_wide_front_band_keeps_order_across_background_and_stations(
    multiplier: int, count: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = staircase_station_seed(multiplier, 6)
    pairs = 12
    row, origin = literal_staircase_row(seed, multiplier, pairs)
    # The band starts inside the characteristic and crosses several stations.
    start = 606 + 2 * pairs - origin + 4
    expected = tuple(map(int, row[start : start + count]))
    assert len(expected) == count
    term = front_term(seed, multiplier, pairs, monkeypatch)
    work = _check_band_work(term, start, expected)
    assert work["front_band_hits"] == 1
    assert work["front_admissions"] == 1


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("offset", (0, 7, 10, 31, 32, 35, 266, 270, 300))
def test_wide_front_band_clips_each_ordered_station(
    multiplier: int, offset: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = staircase_station_seed(multiplier, 6)
    pairs = 12
    row, origin = literal_staircase_row(seed, multiplier, pairs)
    start = 606 + 2 * pairs - origin + offset
    count = 258
    term = front_term(seed, multiplier, pairs, monkeypatch)
    expected = tuple(map(int, row[start : start + count]))
    assert _check_band_work(term, start, expected)["front_band_hits"] == 1


def test_five_front_requires_the_leading_port_for_selected_width() -> None:
    """An identical transported strip can have different physical births."""
    raw = list(str(staircase_station_seed(5, 3))[::-1])
    compiler = NumberCompiler(shared_cache=False)
    bands: list[tuple[int, ...]] = []
    selected: list[int | None] = []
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

        for _ in range(2):
            value = 5 * int(str(value)[::-1])
            widths.append(len(str(value)))
        pair = project_selected_phase(
            FiveReverseTermQuery(4, seed=seed, max_state_bits=10000),
            LucasPhaseDemand(4, required=1),
            "width",
        )
        assert isinstance(pair, SelectedWidth)
        assert pair.residue_mod9 == (widths[2] - widths[1] + widths[4] - widths[3]) % 9
        assert pair.physical_admission_steps == 0
        assert pair.source_port_layers == 4
        assert pair.physical_post_admission_steps == 0

        later = project_selected_phase(
            FiveReverseTermQuery(6, seed=seed, max_state_bits=10000),
            LucasPhaseDemand(6, required=1),
            "width",
        )
        assert isinstance(later, SelectedWidth)
        assert later.residue_mod9 is None
        assert later.reason == "later selected width needs a closed source seam"
    assert bands[0] == bands[1]
    assert selected == [1, 0]


def test_six_station_front_charges_and_rolls_back_each_receiving_leg() -> None:
    raw = tuple(map(int, str(staircase_station_seed(2, 6))[::-1]))
    law = PaddedFrontLaw(
        lambda a, b, c: stencil_cell(c, b, a), bytes((5, 1, 6, 6, 6, 6, 4, 8))
    )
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
    assert front is not None and front.station_count == 6
    assert ledger.account_usage(owner) == (1, required)
    ledger.release(owner, entries=1, nodes=required)
    assert ledger.nodes == ledger.entries == 0

    corrupted = list(raw)
    corrupted[606 + 32 + 5 * 258 + 2] = 9
    assert law.issue(corrupted, 606, len(corrupted) - 4, ledger, owner) is None
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 5))
def test_literal_fixed_train_retains_compact_authenticated_geometry(
    multiplier: int,
) -> None:
    raw = tuple(map(int, str(staircase_station_seed(multiplier, 12))[::-1]))
    if multiplier == 2:
        law = PaddedFrontLaw(
            lambda a, b, c: stencil_cell(c, b, a), bytes((5, 1, 6, 6, 6, 6, 4, 8))
        )
        pitch, cap = 258, 4
    else:
        law = PaddedFrontLaw(five_padded_cell, bytes((8, 4, 6, 1, 5)))
        pitch, cap = 259, 1
    ledger = ResourceLedger(max_nodes=10000)
    owner = ledger.register("front-result", "temporary_work")
    front = law.issue(raw, 606, len(raw) - cap, ledger, owner)
    assert front is not None and front.repeated is not None
    assert tuple(front.stations[i] for i in range(12)) == tuple(
        638 + pitch * i for i in range(12)
    )
    assert front.station_at_or_before(638 + pitch * 8 + 7) == 8
    assert front.retained_nodes < 32 + 48 * 12
    assert ledger.account_usage(owner) == (1, front.retained_nodes)
    ledger.release(owner, entries=1, nodes=front.retained_nodes)
    corrupted = list(raw)
    corrupted[638 + pitch * 8 + 2] = 9
    assert law.issue(corrupted, 606, len(raw) - cap, ledger, owner) is None
    assert ledger.nodes == ledger.entries == 0
