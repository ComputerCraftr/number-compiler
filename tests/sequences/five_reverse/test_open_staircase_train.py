"""Open-boundary controls for a staircase driving five-reversal stations."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler.arithmetic.automata.padded_front import PaddedFrontLaw
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.five_reverse.padded_edge import five_padded_cell
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _forbid(*args: object, **kwargs: object) -> Never:
    pytest.fail("a checked front opened the full endpoint")


def _cell(a: int, b: int, c: int) -> int:
    first = 5 * (a % 2) + b // 2
    second = 5 * (b % 2) + c // 2
    return 5 * (second % 2) + first // 2


def _raw_source(rotation: int, *, staircase: bool) -> list[int]:
    raw = [3] * 335
    if staircase:
        word = "9876543210"
        raw[:10] = map(int, word[rotation:] + word[:rotation])
    for station in (32, 291):
        raw[station : station + 5] = map(int, "84615")
    return raw


def _raw_step(raw: list[int]) -> list[int]:
    return [
        _cell(left, middle, right)
        for left, middle, right in zip([3, 3] + raw, [3] + raw, raw, strict=False)
    ]


@pytest.mark.parametrize("rotation", range(10))
@pytest.mark.parametrize("offset", (20, 32))
def test_raw_front_through_the_second_station(rotation: int, offset: int) -> None:
    word = "9876543210"
    raw = list(map(int, word[rotation:] + word[:rotation])) + [3] * 325
    for station in (offset, offset + 259):
        raw[station : station + 5] = map(int, "84615")
    ledger = ResourceLedger()
    law = PaddedFrontLaw(five_padded_cell, bytes((8, 4, 6, 1, 5)))
    receipt = law.issue(
        raw, 0, len(raw), ledger, ledger.register("front-test", "temporary_work")
    )
    assert receipt is not None
    for pairs in range(150):
        first = 2 * pairs
        assert law.read(receipt, pairs, first, 10, ledger) == tuple(
            raw[first : first + 10]
        )
        raw = _raw_step(raw)


@pytest.mark.parametrize(("rotation", "first"), ((0, "22615"), (1, "54615")))
def test_staircase_changes_both_open_station_receivers(
    rotation: int, first: str
) -> None:
    driven = _raw_source(rotation, staircase=True)
    control = _raw_source(rotation, staircase=False)
    differences: dict[int, tuple[int, str, str]] = {}
    for pair in range(144):
        for station in (32, 291):
            if station not in differences and (
                driven[station : station + 5] != control[station : station + 5]
            ):
                differences[station] = (
                    pair,
                    "".join(map(str, driven[station : station + 5])),
                    "".join(map(str, control[station : station + 5])),
                )
        driven, control = _raw_step(driven), _raw_step(control)
    assert differences == {32: (12, first, "84615"), 291: (143, "22615", "84615")}


def _physical_source(staircase: bool) -> int:
    # The protected physical units inlet is followed by enough threes that
    # its influence cannot enter either checked receiving cone.
    word = "512966670" + "3" * 341
    word += ("9876543210" if staircase else "3" * 10) + "3" * 22
    word += "84615" + "3" * 254 + "84615" + "3" * 70 + "1"
    return int(word[::-1])


def _rotated_source(rotation: int, offset: int) -> int:
    word = "9876543210"
    staircase = word[rotation:] + word[:rotation]
    source = "512966670" + "3" * 341 + staircase + "3" * (offset - 10)
    source += "84615" + "3" * 254 + "84615" + "3" * 70 + "1"
    return int(source[::-1])


def _literal(seed: int, pairs: int) -> tuple[str, int]:
    origin = 0
    for _ in range(pairs):
        before = str(seed)
        odd = 5 * int(before[::-1])
        origin += len(before) + 1 - len(str(odd))
        seed = 5 * int(str(odd)[::-1])
    return str(seed)[::-1], origin


@pytest.mark.parametrize(("pairs", "station"), ((12, 382), (143, 641)))
def test_physical_open_staircase_uses_the_two_station_front(
    pairs: int, station: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _physical_source(staircase=True)
    digits, origin = _literal(seed, pairs)
    start = station - origin
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
    with FiveReverseTerm(seed, 2 * pairs, max_state_bits=6000) as term:
        assert term.read_digit_band(start, 5) == tuple(
            map(int, digits[start : start + 5])
        )
        assert term.read_digit_band(start, 5) == tuple(map(int, "22615"))
        assert term.resource_ledger.counters["reflected_strip_front_band_hits"] == 2
        assert term.resource_ledger.counters["reflected_strip_front_admissions"] == 1


@pytest.mark.parametrize("pairs", (11, 12, 13, 142, 143, 144))
def test_physical_front_output_and_successor_at_both_receiving_seams(
    pairs: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _physical_source(staircase=True)
    digits, origin = _literal(seed, pairs)
    # Follow the moving characteristic through both station contacts. A
    # matched endpoint alone does not authenticate the following front.
    start = 350 + 2 * pairs - origin
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
    with FiveReverseTerm(seed, 2 * pairs, max_state_bits=6000) as term:
        assert term.read_digit_band(start, 10) == tuple(
            map(int, digits[start : start + 10])
        )
        assert term.resource_ledger.counters["reflected_strip_front_band_hits"] == 1
        assert term.resource_ledger.counters["reflected_strip_front_admissions"] == 1


def test_read_behind_the_proved_front_uses_the_exact_fallback() -> None:
    seed = _physical_source(staircase=True)
    digits, origin = _literal(seed, 143)
    start = 630 - origin
    with FiveReverseTerm(seed, 286, max_state_bits=6000) as term:
        assert term.read_digit_band(start, 5) == tuple(
            map(int, digits[start : start + 5])
        )
        assert term.resource_ledger.counters["reflected_strip_front_admissions"] == 1
        assert not term.resource_ledger.counters.get("reflected_strip_front_band_hits")


@pytest.mark.parametrize("rotation", range(10))
@pytest.mark.parametrize("offset", (20, 32))
def test_rotations_transport_both_real_station_inlets(
    rotation: int, offset: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _rotated_source(rotation, offset)
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
    for station in (offset, offset + 259):
        pairs = max(8, (station - 10) // 2 + 1)
        digits, origin = _literal(seed, pairs)
        start = 350 + 2 * pairs - origin
        with FiveReverseTerm(seed, 2 * pairs, max_state_bits=6000) as term:
            assert term.read_digit_band(start, 10) == tuple(
                map(int, digits[start : start + 10])
            )
            assert term.resource_ledger.counters["reflected_strip_front_band_hits"] == 1


@pytest.mark.parametrize("mutation", ("staircase", "first", "second", "gap", "edge"))
def test_mutated_front_issuance_preserves_exact_fallback(mutation: str) -> None:
    seed = _rotated_source(0, 32)
    word = list(str(seed)[::-1])
    at = {"staircase": 354, "first": 384, "second": 643, "gap": 500, "edge": 0}[
        mutation
    ]
    word[at] = str((int(word[at]) + 1) % 10)
    seed = int("".join(word)[::-1])
    digits, origin = _literal(seed, 12)
    start = 382 - origin
    with FiveReverseTerm(seed, 24, max_state_bits=6000) as term:
        assert term.read_digit_band(start, 5) == tuple(
            map(int, digits[start : start + 5])
        )
        assert not term.resource_ledger.counters.get("reflected_strip_front_admissions")


def test_cli_front_hermite_reads_only_the_issued_physical_band(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    import json

    from number_compiler.api.cli import main

    seed = _physical_source(staircase=True)
    digits, origin = _literal(seed, 12)
    start, count = 382 - origin, 5
    selected = tuple(map(int, digits[start : start + count]))
    expected = [
        sum((-1) ** i * digit for i, digit in enumerate(selected)) % 16,
        sum(i * (-1) ** (i - 1) * digit for i, digit in enumerate(selected) if i) % 16,
    ]
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
    args = [
        "5rev10",
        "--seed",
        str(seed),
        "--nth",
        "24",
        "--no-value",
        "--max-state-bits",
        "6000",
        "--info",
        "spatial.hermite",
        "--info",
        "metrics",
        "--spatial-band-start",
        str(start),
        "--spatial-band-count",
        str(count),
        "--format",
        "json",
    ]
    assert main(args) == 0
    packet = json.loads(capsys.readouterr().out)
    result = packet["info"]["spatial.hermite"]
    assert result["coefficients"] == expected
    assert (result["radix"], result["coordinate"], result["order"]) == (
        10,
        "z=y-1",
        "units-first",
    )
    assert main([*args, "--max-output-bits", "7"]) == 2
    assert "--max-output-bits" in capsys.readouterr().err


def test_cli_front_hermite_refuses_uncertified_source_without_endpoint(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    import json

    from number_compiler.api.cli import main

    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    result = main(
        [
            "5rev10",
            "--seed",
            "196",
            "--nth",
            "24",
            "--no-value",
            "--info",
            "spatial.hermite",
            "--spatial-band-count",
            "4",
            "--format",
            "json",
        ]
    )
    assert result == 3
    packet = json.loads(capsys.readouterr().out)
    assert packet["info"]["spatial.hermite"]["status"] == "unavailable"


def test_front_hermite_reuses_admitted_source_and_releases_scratch(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = _physical_source(staircase=True)
    digits, origin = _literal(seed, 12)
    start, count = 382 - origin, 5
    selected = tuple(map(int, digits[start : start + count]))
    expected = (
        sum((-1) ** i * digit for i, digit in enumerate(selected)) % 16,
        sum(i * (-1) ** (i - 1) * digit for i, digit in enumerate(selected) if i) % 16,
    )
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    with FiveReverseTerm(seed, 24, max_state_bits=6000) as term:
        assert term.read_spatial_hermite(start, count) == expected
        after_first = (term.resource_ledger.nodes, term.resource_ledger.entries)
        assert term.read_spatial_hermite(start, count) == expected
        assert (term.resource_ledger.nodes, term.resource_ledger.entries) == after_first
        assert term.resource_ledger.counters["reflected_strip_front_admissions"] == 1
        assert term.resource_ledger.counters["reflected_strip_front_band_hits"] == 2


def test_front_hermite_capacity_refusal_keeps_owner_clean(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = _physical_source(staircase=True)
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    with FiveReverseTerm(seed, 24, max_state_bits=6000, max_context_nodes=2000) as term:
        before = term.resource_ledger.nodes, term.resource_ledger.entries
        assert term.read_spatial_hermite(350, 5) is None
        assert (term.resource_ledger.nodes, term.resource_ledger.entries) == before
