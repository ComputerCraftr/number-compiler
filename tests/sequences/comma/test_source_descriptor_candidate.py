"""Untrusted descriptor fold checks; these fixtures do not confer admission."""

import json
from collections.abc import Mapping

import pytest

from number_compiler.sequences.comma.source_descriptor_candidate import (
    DescriptorStep,
    Position,
    SectorKey,
    descriptor_duration_and_cut,
    parse_compact_round_recipes,
    parse_round_recipes_candidate,
    sector_program_from_record,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    EntrySector,
    NearSector,
    Sector,
)


def test_source20_fixed_sector_prefix_matches_literal_steps() -> None:
    from number_compiler.sequences.comma.arithmetic import comma_children
    from number_compiler.sequences.comma.source_cycle_store import parse_source20_prefix
    from tests.sequences.comma.test_source_cycle_store import prefix_record

    prefix = parse_source20_prefix(prefix_record())
    current = 20
    for index in range(1940):
        assert prefix.cut(index, lambda _: None, lambda _: None) == current
        if index < 1939:
            children = comma_children(current)
            assert len(children) == 1
            current = children[0]
    assert current == 100003


def _run(
    steps: tuple[DescriptorStep, ...], programs: Mapping[SectorKey, Sector], cut: int
) -> tuple[int, int]:
    return descriptor_duration_and_cut(
        steps, programs, 5, cut, charge_work=lambda _: None, charge_bits=lambda _: None
    )


def test_native_record_shape_and_phase_key() -> None:
    record = {
        "kind": "Near",
        "phase": 5,
        "leading": 1,
        "delta": 0,
        "headroom": 1,
        "germ_duration": 0,
        "germ_displacement": [0],
    }
    key, sector = sector_program_from_record(record)
    assert key == (5, ("Near", 1, 0, 1))
    assert sector == NearSector(1, 0, 1, 0, (0,))
    record["phase"] = True
    with pytest.raises(ValueError):
        sector_program_from_record(record)
    record["phase"] = 5
    record["unexpected"] = 1
    with pytest.raises(ValueError, match="shape"):
        sector_program_from_record(record)


def test_descriptor_fold_cuts_and_invalid_keys() -> None:
    position: Position = ("Near", 1, 0, 1)
    program = NearSector(1, 0, 1, 0, (0,))
    programs: dict[SectorKey, Sector] = {(5, position): program}
    stop = (DescriptorStep(position, "Stop"),)
    assert _run(stop, programs, 0) == (0, 199999)
    cross = (DescriptorStep(position, "Cross", ("Entry", 1, 1, 0)),)
    assert _run(cross, programs, 0) == (1, 199999)
    assert _run(cross, programs, 1) == (1, 1000000)
    visits: list[int] = []
    assert descriptor_duration_and_cut(
        cross,
        programs,
        5,
        1,
        charge_work=lambda _: None,
        charge_bits=lambda _: None,
        visit=lambda _fragment, amount: visits.append(amount),
    ) == (1, 1000000)
    assert sum(visits) == 1
    with pytest.raises(ValueError, match="exceeds"):
        _run(cross, programs, 2)
    with pytest.raises(ValueError, match="no exact sector"):
        _run(stop, {}, 0)
    with pytest.raises(ValueError, match="node order"):
        _run((DescriptorStep(position, "Next", position),), programs, 0)
    with pytest.raises(ValueError, match="successor does not match"):
        _run((DescriptorStep(position, "Next", ("Entry", 1, 0, 0)), *stop), programs, 0)


def test_bounded_round_recipe_candidate() -> None:
    chart = {"kind": "Near", "leading": 1, "delta": 0, "headroom": 1}
    program = {
        "kind": "Near",
        "phase": 5,
        "leading": 1,
        "delta": 0,
        "headroom": 1,
        "germ_duration": 0,
        "germ_displacement": [0],
    }
    row = {
        "phase": 5,
        "source": chart,
        "descriptor": {"op": "Stop", "source": chart},
        "programs": [program],
    }
    record = {"schema": "comma-round-recipes-v1", "rounds": [row]}
    payload = (json.dumps(record, separators=(",", ":")) + "\n").encode()
    candidate = parse_round_recipes_candidate(payload)
    key: SectorKey = (5, ("Near", 1, 0, 1))
    assert len(candidate.artifact_sha256) == 64
    assert _run(candidate.rounds[key], candidate.programs, 0) == (0, 199999)
    program["phase"] = 6
    invalid = (json.dumps(record, separators=(",", ":")) + "\n").encode()
    with pytest.raises(ValueError, match="differs"):
        parse_round_recipes_candidate(invalid)


def test_compact_round_recovers_implicit_sources_and_crossing() -> None:
    first: Position = ("Entry", 8, 0, 20)
    last: Position = ("Near", 9, 0, 1)
    candidate = parse_compact_round_recipes(
        {
            "schema": "comma-round-recipes-compact-v1",
            "rounds": [
                [5, [[0, 8, 0, 20, 90, 290, 1, 0, [0], [0]], [1, 9, 0, 1, 0, [0]]], 98]
            ],
        }
    )
    assert candidate.rounds[5, first] == (
        DescriptorStep(first, "Next", last),
        DescriptorStep(last, "Cross", ("Entry", 1, 1, 98)),
    )
    assert candidate.programs[5, first] == EntrySector(
        8, 0, 20, 5, 90, 290, 1, 0, (0,), (0,)
    )
    assert candidate.programs[5, last] == NearSector(9, 0, 1, 0, (0,))


@pytest.mark.parametrize(
    ("rounds", "error"),
    [
        ([[True, [[1, 9, 0, 1, 0, [0]]], None]], "natural numbers"),
        ([[5, [[1, 8, 0, 1, 0, [0]]], 98]], "invalid compact decade crossing"),
        ([[5, [[1, 9, 0, 1, 0, [0]]], 99]], "invalid compact decade crossing"),
        (
            [[5, [[1, 9, 0, 1, 0, [0]], [1, 8, 0, 1, 0, [0]]], None]],
            "sectors do not increase",
        ),
        ([[5, [[1, 9, 0, 1, 0, [0]]], None]] * 2, "duplicate compact"),
    ],
)
def test_compact_round_refuses_changed_structure(rounds: object, error: str) -> None:
    with pytest.raises(ValueError, match=error):
        parse_compact_round_recipes(
            {"schema": "comma-round-recipes-compact-v1", "rounds": rounds}
        )
