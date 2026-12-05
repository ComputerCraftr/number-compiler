"""Untrusted cycle proposals never acquire runtime authority by parsing."""

import json
from typing import TypedDict

import pytest

from number_compiler.sequences.comma.source_cycle_candidate import (
    parse_source_cycle_candidate,
    source20_cycle_nth_candidate,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    SourceStopObservation,
    Visit,
    source20_cycle_nth_program_candidate,
)


class RawSourceCycle(TypedDict):
    schema: str
    origin: list[str | int]
    rows: list[dict[str, object]]


def _payload() -> RawSourceCycle:
    rows: list[dict[str, object]] = [
        {
            "kind": "N",
            "digit": 2,
            "phase": (10 + i) % 924,
            "crossings": 1 if i < 313 else 611,
            "fork": 2,
            "selected": "N",
        }
        for i in range(314)
    ]
    return {"schema": "comma-source-cycle-v4", "origin": ["N", 2, 10], "rows": rows}


def _bytes(value: object) -> bytes:
    return (json.dumps(value, separators=(",", ":")) + "\n").encode()


def test_valid_structure_is_only_a_candidate() -> None:
    candidate = parse_source_cycle_candidate(_bytes(_payload()))
    assert len(candidate.rows) == 314
    assert len(candidate.artifact_sha256) == 64
    assert (
        source20_cycle_nth_candidate(
            candidate, 0, charge_work=lambda _: None, charge_bits=lambda _: None
        )
        == 20
    )
    visited: list[tuple[object, int]] = []
    assert (
        source20_cycle_nth_candidate(
            candidate,
            1,
            charge_work=lambda _: None,
            charge_bits=lambda _: None,
            visit=lambda fragment, amount: visited.append((fragment, amount)),
        )
        == 22
    )
    assert sum(amount for _, amount in visited) == 1
    with pytest.raises(ValueError, match="physical first stop"):
        source20_cycle_nth_candidate(
            candidate,
            412_987_859,
            charge_work=lambda _: None,
            charge_bits=lambda _: None,
        )


@pytest.mark.parametrize(
    "field,value", [("digit", True), ("selected", "X"), ("crossings", -1)]
)
def test_bad_row_is_rejected(field: str, value: object) -> None:
    proposal = _payload()
    proposal["rows"][0][field] = value
    with pytest.raises(ValueError):
        parse_source_cycle_candidate(_bytes(proposal))


def test_noncanonical_and_unclosed_proposals_are_rejected() -> None:
    proposal = _payload()
    with pytest.raises(ValueError, match="canonical"):
        parse_source_cycle_candidate(json.dumps(proposal).encode())
    crossings = proposal["rows"][-1]["crossings"]
    assert type(crossings) is int
    proposal["rows"][-1]["crossings"] = crossings - 1
    with pytest.raises(ValueError, match="ordered child"):
        parse_source_cycle_candidate(_bytes(proposal))
    proposal = _payload()
    proposal["rows"][1] = proposal["rows"][0]
    with pytest.raises(ValueError, match="repeats"):
        parse_source_cycle_candidate(_bytes(proposal))


def test_source20_early_prefix_and_weighted_visits() -> None:
    candidate = parse_source_cycle_candidate(_bytes(_payload()))
    value = 20
    expected = {0: value}
    for index in range(1, 25):
        base = value + 10 * (value % 10)
        (value,) = tuple(
            base + digit for digit in range(1, 10) if str(base + digit)[0] == str(digit)
        )
        expected[index] = value
    visits: list[int] = []

    def record_visit(_fragment: object, count: int) -> None:
        visits.append(count)

    for index in (0, 1, 4, 24):
        visits.clear()
        actual = source20_cycle_nth_candidate(
            candidate,
            index,
            charge_work=lambda _: None,
            charge_bits=lambda _: None,
            visit=record_visit,
        )
        assert actual == expected[index]
        assert sum(visits) == index


def test_program_candidate_requires_checked_prefix_callback() -> None:
    candidate = parse_source_cycle_candidate(_bytes(_payload()))
    with pytest.raises(TypeError, match="prefix evaluator must be callable"):
        source20_cycle_nth_program_candidate(
            candidate,
            {},
            {},
            (),
            0,
            charge_work=lambda _: None,
            charge_bits=lambda _: None,
            prefix_cut=None,  # type: ignore[arg-type]
        )


def test_program_candidate_fails_closed_on_missing_rounds() -> None:
    from number_compiler.sequences.comma.source_cycle_store import parse_source20_prefix
    from tests.sequences.comma.test_source_cycle_store import prefix_record

    candidate = parse_source_cycle_candidate(_bytes(_payload()))
    prefix = parse_source20_prefix(prefix_record())

    def prefix_cut(index: int, visitor: Visit | None) -> int:
        return prefix.cut(index, lambda _: None, lambda _: None, visitor)

    visits: list[int] = []
    stops: list[SourceStopObservation] = []
    assert (
        source20_cycle_nth_program_candidate(
            candidate,
            {},
            {},
            (),
            1939,
            charge_work=lambda _: None,
            charge_bits=lambda _: None,
            prefix_cut=prefix_cut,
            visit=lambda _fragment, amount: visits.append(amount),
            observe_stop=stops.append,
        )
        == 100003
    )
    assert sum(visits) == 1939
    assert stops == [SourceStopObservation(20, 19999999918, 412987858, 1939, 5, 10, 2)]
    assert (
        source20_cycle_nth_program_candidate(
            candidate,
            {},
            {},
            (),
            0,
            charge_work=lambda _: None,
            charge_bits=lambda _: None,
            prefix_cut=prefix_cut,
        )
        == 20
    )
    assert (
        source20_cycle_nth_program_candidate(
            candidate,
            {},
            {},
            (),
            1939,
            charge_work=lambda _: None,
            charge_bits=lambda _: None,
            prefix_cut=prefix_cut,
        )
        == 100003
    )
    with pytest.raises(ValueError, match="missing prelude round recipes"):
        source20_cycle_nth_program_candidate(
            candidate,
            {},
            {},
            (),
            412_987_859,
            charge_work=lambda _: None,
            charge_bits=lambda _: None,
            prefix_cut=prefix_cut,
        )
