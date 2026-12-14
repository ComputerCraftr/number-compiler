"""Cold irregular front actions, their source guards, and physical callers."""

from __future__ import annotations

from collections.abc import Callable
from itertools import accumulate

import pytest

from number_compiler.arithmetic.automata.padded_front import PaddedFrontLaw
from number_compiler.arithmetic.automata.padded_front_graph import (
    FrontGraph,
    UnclosedFront,
)
from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.padded_collision import padded_cell
from number_compiler.sequences.five_reverse.padded_edge import five_padded_cell
from tests.sequences.double_reverse.test_multistation_front import front_term
from tests.support.reflected_staircase import (
    literal_staircase_row,
    staircase_station_seed,
)

_HEAD = bytes(range(9, -1, -1))
_GAPS = (5, 11, 4, 17, 8, 13)


def _law(multiplier: int) -> PaddedFrontLaw:
    return PaddedFrontLaw(
        padded_cell if multiplier == 2 else five_padded_cell,
        bytes(map(int, "51666648" if multiplier == 2 else "84615")),
    )


def _literal_frame(
    cell: Callable[[int, int, int], int], frame: bytes, ports: bytes
) -> bytes:
    assert len(ports) % 2 == 0
    for offset in range(0, len(ports), 2):
        data = frame + ports[offset : offset + 2]
        frame = bytes(
            cell(a, b, c) for a, b, c in zip(data, data[1:], data[2:], strict=False)
        )
    return frame


def _reference_power(
    cell: Callable[[int, int, int], int], frame: bytes, motif: bytes, exponent: int
) -> bytes:
    # Independent bounded literal oracle. Its finite orbit is only used in
    # tests, not the source receipt or production action identity.
    seen: dict[bytes, int] = {}
    rows: list[bytes] = []
    while frame not in seen:
        seen[frame] = len(rows)
        rows.append(frame)
        frame = _literal_frame(cell, frame, motif)
        assert len(rows) < 1024
    entry = seen[frame]
    selected = (
        exponent
        if exponent < len(rows)
        else entry + (exponent - entry) % (len(rows) - entry)
    )
    return rows[selected]


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("rotation", (0, 1, 7))
def test_irregular_literal_all_prefixes(multiplier: int, rotation: int) -> None:
    law = _law(multiplier)
    head = _HEAD[rotation:] + _HEAD[:rotation]
    gaps = (*_GAPS, 41, 29, 7, 42, 14, 9, 10)
    original = (
        head
        + b"\x03" * 23
        + b"".join(law.station + b"\x03" * gap for gap in gaps)
        + b"\x03" * 120
    )
    ledger = ResourceLedger()
    owner = ledger.register("irregular-test", "temporary_work")
    front = law.issue(original, 0, len(original), ledger, owner)
    assert front is not None and isinstance(front.stations, FrontGraph)
    assert not front.legs and front.repeated is None
    assert ledger.account_usage(owner) == (1, front.retained_nodes)
    raw = original
    for pairs in range((len(original) - 30) // 2):
        for shift, count in ((0, 10), (4, 25), (10, 16)):
            assert law.read(front, pairs, 2 * pairs + shift, count, ledger) == tuple(
                raw[shift : shift + count]
            )
        raw = bytes(
            law.cell(a, b, c) for a, b, c in zip(raw, raw[1:], raw[2:], strict=False)
        )
    ledger.release(owner, entries=1, nodes=front.retained_nodes)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 5))
def test_nested_irregular_grammar_powers_before_occurrence_expansion(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    law = _law(multiplier)
    ledger = ResourceLedger()
    owner = ledger.register("irregular-slps", "temporary_work")
    arena = SLPArena()
    head = arena.concat(arena.word(_HEAD), arena.repeat(arena.terminal(3), 22))

    def packet(gap: int) -> int:
        return arena.concat(
            arena.word(law.station), arena.repeat(arena.terminal(3), gap)
        )

    def motif(gaps: tuple[int, ...]) -> int:
        return arena.concat_many(packet(gap) for gap in gaps)

    def word(gaps: tuple[int, ...]) -> bytes:
        return b"".join(law.station + b"\x03" * gap for gap in gaps)

    a, b = _GAPS, tuple(reversed(_GAPS))
    ma, mb = word(a), word(b)
    # This full source has no single repeating pitch word. Both long regions
    # and their join must be authenticated and composed independently.
    bridge_gap = 42 if len(law.station) % 2 == 0 else 43
    bridge = law.station + b"\x03" * bridge_gap
    n = 1 << 4096

    def source(copies: int) -> int:
        train = arena.concat_many(
            (
                arena.repeat(motif(a), copies),
                packet(bridge_gap),
                arena.repeat(motif(b), copies),
            )
        )
        return arena.concat(head, train)

    def forbid(*args: object, **kwargs: object) -> None:
        raise AssertionError("expanded an astronomical source grammar")

    monkeypatch.setattr(SLPArena, "materialize", forbid)
    small = law.issue_repeated_slp(arena, source(16), ledger, owner)
    huge = law.issue_repeated_slp(arena, source(n), ledger, owner)
    assert small is not None and huge is not None
    assert isinstance(small.stations, FrontGraph) and isinstance(
        huge.stations, FrontGraph
    )
    assert huge.station_count == 2 * len(a) * n + 1
    assert len(huge.stations.geometry) == len(small.stations.geometry)
    assert huge.stations.states == small.stations.states
    assert huge.retained_nodes <= small.retained_nodes + 2 * len(huge.stations.states)
    assert huge.stations[0] == 32
    assert huge.stations[n * len(a)] == 32 + n * len(ma)
    offsets = tuple(accumulate((len(law.station) + gap for gap in b), initial=0))
    last_base = 32 + n * len(ma) + len(bridge) + (n - 1) * len(mb)
    assert huge.stations[-1] == last_base + offsets[-2]
    assert (
        huge.station_at_or_before(last_base + offsets[-2] + 3) == huge.station_count - 1
    )
    frame = _literal_frame(law.cell, _HEAD, b"\x03" * 22)
    frame = _reference_power(law.cell, frame, ma, n)
    frame = _literal_frame(law.cell, frame, bridge)
    frame = _reference_power(law.cell, frame, mb, n - 1)
    for age in (0, 2, 6, len(mb) - 2):
        expected = _literal_frame(law.cell, frame, mb[:age])
        pairs = (last_base - 10 + age) // 2
        assert law.read(huge, pairs, 2 * pairs, 10, ledger) == tuple(expected)
    # A malformed packet in the middle must invalidate the entire source.
    invalid = arena.concat(arena.word(law.station), arena.repeat(arena.terminal(4), 42))
    corrupt = arena.concat(head, arena.concat(arena.repeat(motif(a), n), invalid))
    before = (ledger.entries, ledger.nodes)
    assert law.issue_repeated_slp(arena, corrupt, ledger, owner) is None
    assert (ledger.entries, ledger.nodes) == before
    ledger.release(owner, entries=2, nodes=small.retained_nodes + huge.retained_nodes)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 5))
def test_irregular_graph_budget_rollback(multiplier: int) -> None:
    law = _law(multiplier)
    raw = (
        _HEAD
        + b"\x03" * 22
        + b"".join(law.station + b"\x03" * gap for gap in _GAPS * 2)
    )
    ledger = ResourceLedger(max_nodes=80)
    owner = ledger.register("irregular-budget", "temporary_work")
    with pytest.raises(BlockContextBudgetExceeded):
        law.issue(raw, 0, len(raw), ledger, owner)
    assert ledger.account_usage(owner) == (0, 0)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 5))
def test_physical_owner_consumes_irregular_graph(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    pitches = (17, 23, 31, 42, 49, 68)
    seed = staircase_station_seed(multiplier, 14, pitches=pitches)
    pairs = 180
    row, origin = literal_staircase_row(seed, multiplier, pairs)
    start = 606 + 2 * pairs - origin
    term = front_term(seed, multiplier, pairs, monkeypatch)
    assert term.read_digit_band(start, 24) == tuple(map(int, row[start : start + 24]))
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.reflected_strip_work or ())
    assert work["front_admissions"] == 1
    assert work["front_band_hits"] == 1


@pytest.mark.parametrize("multiplier", (2, 5))
def test_short_irregular_front_uses_direct_legs(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    law = _law(multiplier)
    raw = (
        _HEAD
        + b"\x03" * 22
        + b"".join(law.station + b"\x03" * gap for gap in _GAPS * 2)
    )
    ledger = ResourceLedger()
    owner = ledger.register("short-five-front", "temporary_work")

    def no_graph(*args: object, **kwargs: object) -> None:
        raise AssertionError("short five front acquired a graph")

    monkeypatch.setattr(
        "number_compiler.arithmetic.automata.padded_front.compile_front_graph", no_graph
    )
    front = law.issue(raw, 0, len(raw), ledger, owner)
    assert front is not None and len(front.legs) == 25
    physical = raw
    for pairs in range(20):
        assert law.read(front, pairs, 2 * pairs, 10, ledger) == tuple(physical[:10])
        physical = bytes(
            law.cell(a, b, c)
            for a, b, c in zip(physical, physical[1:], physical[2:], strict=False)
        )


@pytest.mark.parametrize("multiplier", (2, 5))
def test_unclosed_literal_graph_falls_back_to_direct_legs(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    law = _law(multiplier)
    raw = (
        _HEAD
        + b"\x03" * 22
        + b"".join(law.station + b"\x03" * gap for gap in (*_GAPS, *_GAPS, 19))
    )
    ledger = ResourceLedger()
    owner = ledger.register("unclosed-front", "temporary_work")

    def unclosed(*args: object, **kwargs: object) -> None:
        raise UnclosedFront("test closure")

    monkeypatch.setattr(
        "number_compiler.arithmetic.automata.padded_front.compile_front_graph", unclosed
    )
    front = law.issue(raw, 0, len(raw), ledger, owner)
    assert front is not None and len(front.legs) == 27
    assert law.read(front, 0, 0, 10, ledger) == tuple(raw[:10])
    ledger.release(owner, entries=1, nodes=front.retained_nodes)
    assert ledger.nodes == ledger.entries == 0
