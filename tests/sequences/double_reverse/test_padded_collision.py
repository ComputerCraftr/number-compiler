"""Physical controls for the admitted padded 2rev10 contacts and ring terminals."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler import DoubleReverseTermQuery, NumberCompiler
from number_compiler.arithmetic.automata.staircase_ring import (
    bounded_ring_terminal,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.source_types import DoubleReverseSource
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)
from tests.support.private_attributes import private_test_attribute


def _issued_source(term: DoubleReverseTerm) -> DoubleReverseSource:
    source = private_test_attribute(term, "_source")
    assert isinstance(source, DoubleReverseSource)
    return source


def _literal(seed: int, ticks: int) -> tuple[int, ...]:
    for _ in range(ticks):
        seed = 2 * int(str(seed)[::-1])
    return tuple(map(int, str(seed)[::-1]))


def _units(raw: int, ticks: int) -> int:
    # These physical sources start with leading 17 and units 42.
    # An even pair either has two births or none, alternating from quiet.
    return raw - (ticks + 2) // 4


def _forbid(*_args: object, **_kwargs: object) -> Never:
    pytest.fail("an admitted padded band opened a temporal child or endpoint")


def _train_source(gap: int = 0) -> int:
    return int(
        (
            "2433"
            + "3" * 600
            + "0792"
            + "3" * gap
            + ("51666648" + "3" * 250) * 2
            + "51666648"
            + "3" * 200
            + "3371"
        )[::-1]
    )


@pytest.mark.parametrize("gap", (0, 2))
def test_train_channels_keep_both_phases_through_the_second_contact(
    gap: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    station = 608 + gap
    seed = _train_source(gap)
    monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", _forbid)
    monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_window", _forbid)
    for block, raw_cut in (
        (5, station - 6),
        (6, station - 6),
        (65 + gap // 2, station + 252),
        (71 + gap // 2, station + 252),
        (137, station + 510),
    ):
        # Both complete padded blocks and the intervening two-tick response.
        for ticks in (4 * block, 4 * block + 2):
            start = _units(raw_cut, ticks)
            literal = _literal(seed, ticks)
            with DoubleReverseTerm(seed, ticks, max_state_bits=8192) as term:
                assert term.read_digit_band(start, 28) == literal[start : start + 28]
                assert term.digit(start + 3) == literal[start + 3]
                assert term.width() == len(literal)
                assert (
                    term.resource_ledger.counters["reflected_strip_contact_band_hits"]
                    == 1
                )


@pytest.mark.parametrize("ticks", (20, 22, 36, 144))
def test_emitter_run_insertion_preserves_the_join_and_both_outputs(
    ticks: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = int(("2433" + "3" * 240 + "07925148" + "3" * 220 + "3371")[::-1])
    literal = _literal(seed, ticks)
    start = _units(247, ticks)
    monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", _forbid)
    with DoubleReverseTerm(seed, ticks) as term:
        assert term.read_digit_band(start, 132) == literal[start : start + 132]
        assert term.resource_ledger.counters["reflected_strip_contact_band_hits"] == 1


@pytest.mark.parametrize(
    "change", ("packet", "station", "gap", "leading", "units", "tail")
)
def test_changed_carry_source_and_open_boundaries_use_exact_fallback(
    change: str,
) -> None:
    word = "2433" + "3" * 60 + "079251666648" + "3" * 60 + "3371"
    offset, digit = {
        "packet": (65, "2"),
        "station": (68, "4"),
        "gap": (68, "3"),
        "leading": (len(word) - 2, "6"),
        "units": (0, "8"),
        "tail": (len(word) - 5, "9"),
    }[change]
    if change == "gap":
        word = word[:offset] + digit + word[offset:]
    else:
        word = word[:offset] + digit + word[offset + 1 :]
    seed = int(word[::-1])
    literal = _literal(seed, 24)
    with DoubleReverseTerm(seed, 24) as term:
        assert term.read_digit_band(48, 9) == literal[48:57]
        assert not term.resource_ledger.counters.get(
            "reflected_strip_contact_admissions"
        )


def test_receiving_cut_cannot_leak_into_the_open_halo() -> None:
    seed = int(("2433" + "3" * 75 + "079251666648" + "3" * 70 + "3371")[::-1])
    with DoubleReverseTerm(seed, 28) as term:
        assert term.read_digit_band(1, 5) == _literal(seed, 28)[1:6]
        assert not term.resource_ledger.counters.get(
            "reflected_strip_contact_band_hits"
        )
        admission = _issued_source(term).padded_contact
        assert admission is not None
        object.__setattr__(
            _issued_source(term), "padded_contact", admission._replace(phase=2)
        )
        try:
            with pytest.raises(ValueError, match="binding changed"):
                term.read_digit_band(70, 5)
        finally:
            object.__setattr__(_issued_source(term), "padded_contact", admission)


def test_admitted_band_requires_the_owned_inlet_snapshot() -> None:
    seed = int(("2433" + "3" * 60 + "07925148" + "3" * 60 + "3371")[::-1])
    with DoubleReverseTerm(seed, 28) as term:
        assert _issued_source(term).padded_contact is not None
        inlet = term.source_digits
        copied_inlet = tuple(iter(inlet))
        assert copied_inlet == inlet and copied_inlet is not inlet
        term.source_digits = copied_inlet
        try:
            with pytest.raises(ValueError, match="binding changed"):
                term.read_digit_band(70, 5)
        finally:
            term.source_digits = inlet
        assert term.read_digit_band(70, 5) == _literal(seed, 28)[70:75]


@pytest.mark.parametrize("rotation", (0, 3, 9))
@pytest.mark.parametrize("tick", (46, 66))
def test_staircase_receiver_preserves_rotation_and_physical_orientation(
    rotation: int,
    tick: int,
) -> None:
    reversed_anchor = "9876543210"
    tiled = reversed_anchor[rotation:] + reversed_anchor[:rotation]
    seed = int(("2433" + tiled * 38 + "3371")[::-1])
    compiler = NumberCompiler(shared_cache=False)
    try:
        issued = compiler.project(DoubleReverseTermQuery(tick, seed=seed))
        assert issued.read_digit_band(100, 25) == _literal(seed, tick)[100:125]
        metrics = issued.execution_metrics()
        assert metrics is not None
        work = dict(metrics.construction.reflected_strip_work or ())
        assert work.get("staircase_checkpoint_hits", 0) == int(tick > 64)
        assert work["staircase_local_sheets"] == tick
        assert (
            dict(metrics.construction.reflected_strip_work or ())["staircase_band_hits"]
            == 1
        )
    finally:
        compiler.clear_powered_cache()


def test_bounded_ring_terminals_preserve_digits_and_decode_checkpoint_phase() -> None:
    assert bounded_ring_terminal(1 << 754131) == bytes((8, 0, 2, 4, 6, 9, 1, 3, 5, 7))
    assert bounded_ring_terminal(1 << 96158) == bytes((4, 4, 1, 9, 8, 0, 1, 6, 2, 1))
    assert bounded_ring_terminal(39_591_935) == bytes(range(10))
    assert bounded_ring_terminal(33) == bytes((7, 2, 6, 2, 7, 9, 1, 8, 1, 2))


def test_cyclic_inlet_does_not_authenticate_the_open_train_seam() -> None:
    from number_compiler.sequences.double_reverse.padded_collision import padded_cell

    # Same reflected staircase head at column zero, different left inlet.
    assert padded_cell(3, 3, 9) == 5
    assert padded_cell(1, 0, 9) == 2


def test_physical_band_reads_each_ordered_inlet_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse import padded_collision
    from tests.support.padded_source_reads import (
        assert_ordered_band,
        record_padded_reads,
    )

    seed = _train_source()
    ticks, start, count = 22, _units(602, 22), 28
    expected = _literal(seed, ticks)
    visits = record_padded_reads(monkeypatch, padded_collision, "_window_reader")
    monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", _forbid)
    with DoubleReverseTerm(seed, ticks, max_state_bits=8192) as term:
        assert_ordered_band(term, expected, start, count, visits)
