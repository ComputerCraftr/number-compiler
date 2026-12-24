"""Independent physical controls for source-owned growing-edge actions."""

from __future__ import annotations

import sys

import pytest

from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0_CELL_CAP,
    C0PointedDemand,
    C0PointedOwner,
)

pytestmark = pytest.mark.validation


def _literal_rows(ticks: set[int], *, seed: int = 1) -> dict[int, str]:
    """Compute canonical physical rows using integer reversal and multiplication."""
    old_limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        value = seed
        rows: dict[int, str] = {}
        for tick in range(max(ticks) + 1):
            text = str(value)
            if tick in ticks:
                rows[tick] = text
            if tick < max(ticks):
                value = 2 * int(text[::-1])
        return rows
    finally:
        sys.set_int_max_str_digits(old_limit)


def _lsd_prefix(row: str, width: int) -> bytes:
    return bytes(int(digit) for digit in reversed(row[-width:]))


def test_growing_edge_literal_checkpoints() -> None:
    rows = _literal_rows({16, 28, 208, 212, 213, 225})
    assert rows[16] == "17781568"
    assert rows[28].startswith("17781675")
    assert rows[208].startswith("17781675")
    assert rows[212].startswith("1767642")
    assert _lsd_prefix(rows[213], 7) == bytes((2, 4, 3, 5, 3, 9, 4))
    assert _lsd_prefix(rows[225], 7) == bytes((2, 4, 3, 5, 3, 9, 4))
    assert len(rows[225]) - len(rows[213]) == 6


def test_source_owned_face_stream_matches_physical_rows() -> None:
    owner = C0PointedOwner(
        C0PointedDemand(1, 16, 0, 4096, 32768),
        max_nodes=10000,
        max_cache_entries=20000,
    )
    assert owner.acquire_rail(213, C0_CELL_CAP, window=(0, 7)) is not None
    receipt = owner.checked_receipt()
    from number_compiler.sequences.double_reverse.c0_growing_rail import (
        GrowingEdgePoint,
        source_packed_tap,
    )

    assert isinstance(receipt, GrowingEdgePoint)
    faces = receipt.first.faces
    assert faces is not None and faces.length == 197
    assert any(run.count > 1 for run in faces.runs)
    frames = b"".join(run.frames * run.count for run in faces.runs)
    rows = _literal_rows(set(range(16, 214)))
    for tick in range(16, 213):
        source = rows[tick] if tick % 2 == 0 else rows[tick][::-1]
        following = rows[tick + 1] if tick % 2 else rows[tick + 1][::-1]
        born = tick % 2 == 1 and int(source[0]) >= 5
        old_tap = 5 if born else 4
        expected = source[:2] + source[3:6] + following[old_tap : old_tap + 2]
        frame = frames[(tick - 16) * 7 : (tick - 15) * 7]
        assert frame == bytes(int(digit) for digit in expected)
        assert source_packed_tap(owner, tick) == int(source[3]) + 10 * int(source[4])
    assert source_packed_tap(owner, 18) == 64
    with pytest.raises(ValueError, match="outside"):
        source_packed_tap(owner, 213)
    unrelated = C0PointedOwner(
        C0PointedDemand(1, 16, 0, 4096, 32768),
        max_nodes=10000,
        max_cache_entries=20000,
    )
    with pytest.raises(ValueError, match="no retained action"):
        source_packed_tap(unrelated, 18)


def test_source_face_scratch_refuses_before_transition(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse import temporal_growing_edge

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("transition started before scratch admission")

    monkeypatch.setattr(temporal_growing_edge, "_advance", forbidden)
    owner = C0PointedOwner(
        C0PointedDemand(1, 16, 0, 4096, 32768),
        max_nodes=2048 + 16 * 197 - 1,
        max_cache_entries=20000,
    )
    assert owner.acquire_rail(213, C0_CELL_CAP, window=(0, 7)) is None
    assert owner.checked_receipt() is None


def test_source_packed_tap_rejects_altered_face() -> None:
    from number_compiler.sequences.double_reverse.c0_growing_rail import (
        GrowingEdgePoint,
        source_packed_tap,
    )

    owner = C0PointedOwner(
        C0PointedDemand(1, 16, 0, 4096, 32768),
        max_nodes=10000,
        max_cache_entries=20000,
    )
    assert owner.acquire_rail(213, C0_CELL_CAP, window=(0, 7)) is not None
    receipt = owner.checked_receipt()
    assert isinstance(receipt, GrowingEdgePoint)
    assert receipt.first.faces is not None
    run = receipt.first.faces.runs[0]
    object.__setattr__(run, "frames", bytes((9,)) + run.frames[1:])
    with pytest.raises(ValueError, match="stale or altered"):
        source_packed_tap(owner, 18)


def test_existing_8710_to_9968_fallback_remains_exact() -> None:
    source = C0PointedOwner(
        C0PointedDemand(1, 8710, 0, 4096, 32768),
        max_nodes=10000,
        max_cache_entries=20000,
    )
    result = source.acquire_rail(9968, C0_CELL_CAP, window=(413, 416))
    assert result is not None and result.intact()
    rows = _literal_rows({9968})
    expected = _lsd_prefix(rows[9968], 416)
    assert (
        result.current
        == expected[result.current_start : result.current_start + len(result.current)]
    )


def test_two_physical_hops_use_the_growing_edge_action(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Both publications come from the action with legacy constructors closed."""
    from number_compiler.sequences.double_reverse import (
        diagonal_c0_aperture,
        packed_c0_aperture,
    )

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("the growing-edge route opened a legacy aperture")

    monkeypatch.setattr(packed_c0_aperture, "issue_packed_c0_aperture", forbidden)
    monkeypatch.setattr(diagonal_c0_aperture, "issue_diagonal_inlet", forbidden)
    owner = C0PointedOwner(
        C0PointedDemand(1, 16, 0, 4096, 32768),
        max_nodes=10000,
        max_cache_entries=20000,
    )
    rows = _literal_rows({212, 213, 224, 225})
    counter = "double_reverse_c0_growing_edge_actions"
    previous = owner.ledger.counters.get(counter, 0)
    for target in (213, 225):
        result = owner.acquire_rail(target, C0_CELL_CAP, window=(0, 7))
        assert result is not None and result.intact()
        assert result.tick == target and result.current_start == 0
        assert result.current == _lsd_prefix(rows[target], 7)
        assert result.prior_units == int(rows[target - 1][-1])
        assert result.units == int(rows[target][-1])
        current = owner.ledger.counters.get(counter, 0)
        assert current > previous, f"growing-edge action was not exercised at {target}"
        previous = current


def test_moving_tap_is_not_a_frozen_coordinate() -> None:
    rows = _literal_rows(set(range(16, 226, 2)))

    def moving_bit(tick: int) -> int:
        return int(int(rows[tick][4]) >= 5)

    def fixed_bit(tick: int, coordinate: int) -> int:
        left_edge = -(tick // 4)
        return int(int(rows[tick][coordinate - left_edge]) >= 5)

    first = tuple(moving_bit(tick) for tick in range(16, 214, 2))
    fixed_first = tuple(fixed_bit(tick, 0) for tick in range(16, 214, 2))
    assert "".join(map(str, first)) == "011101" * 16 + "011"
    assert sum(a != b for a, b in zip(first, fixed_first, strict=True)) == 53
    assert (moving_bit(20), fixed_bit(20, 0)) == (1, 0)

    second = tuple(moving_bit(tick) for tick in range(214, 226, 2))
    fixed_second = tuple(fixed_bit(tick, -49) for tick in range(214, 226, 2))
    assert "".join(map(str, second)) == "101011"
    assert sum(a != b for a, b in zip(second, fixed_second, strict=True)) == 4
    assert (moving_bit(216), fixed_bit(216, -49)) == (0, 1)


def test_equal_edge_coordinate_does_not_bind_a_foreign_phase() -> None:
    rows = _literal_rows({28, 30})
    assert -(28 // 4) == -(30 // 4) == -7
    assert 28 % 2 == 30 % 2 == 0
    assert rows[28].startswith("17781675")
    assert rows[30].startswith("49146503")


def test_conditional_action_stream_matches_literal_moving_tap() -> None:
    """Compare action output with physical rows, without trusting its fixture."""
    from number_compiler.sequences.double_reverse.temporal_growing_edge import (
        finite_growing_edge,
    )

    rows = _literal_rows(set(range(16, 226, 2)) | {213, 225})
    source = bytes(int(digit) for digit in rows[16])
    first = finite_growing_edge(frozenset((source,)), 16, -4, 197, max_work=5000)
    second = finite_growing_edge(first.states, 213, first.edge, 12, max_work=5000)
    for action, ticks in (
        (first, range(16, 214, 2)),
        (second, range(214, 226, 2)),
    ):
        expected = tuple(int(int(rows[tick][4]) >= 5) for tick in ticks)
        observed = tuple(action.right.bit(i) for i in range(action.right.length))
        assert observed == expected
    assert first.edge == -53 and second.edge == -56
    assert first.common_prefix() == _lsd_prefix(rows[213], 7)
    assert second.common_prefix() == _lsd_prefix(rows[225], 7)


def test_six_digit_outer_tap_cannot_claim_the_shielded_action() -> None:
    from number_compiler.sequences.double_reverse.temporal_growing_edge import (
        finite_growing_edge,
    )

    source = bytes(int(digit) for digit in _literal_rows({16})[16][:6])
    with pytest.raises(ValueError, match="ambiguous"):
        finite_growing_edge(frozenset((source,)), 16, -4, 15, tap=5, max_work=5000)


@pytest.mark.parametrize(
    "demand",
    [
        C0PointedDemand(2, 16, 0, 4096, 32768),
        C0PointedDemand(1, 16, 1, 4096, 32768),
        C0PointedDemand(1, 30, 0, 4096, 32768),
    ],
)
def test_foreign_source_demand_does_not_issue_growing_edge_action(
    demand: C0PointedDemand,
) -> None:
    owner = C0PointedOwner(demand, max_nodes=10000, max_cache_entries=20000)
    result = owner.acquire_rail(213, C0_CELL_CAP, window=(0, 7))
    assert owner.ledger.counters.get("double_reverse_c0_growing_edge_actions", 0) == 0
    if result is not None:
        assert result.intact()
        row = _literal_rows({213}, seed=demand.seed)[213]
        digits = _lsd_prefix(row, result.current_start + len(result.current))
        assert result.current == digits[result.current_start :]


def test_unsupported_window_does_not_use_shielded_action() -> None:
    owner = C0PointedOwner(
        C0PointedDemand(1, 16, 0, 4096, 32768),
        max_nodes=10000,
        max_cache_entries=20000,
    )
    result = owner.acquire_rail(213, C0_CELL_CAP, window=(0, 8))
    assert owner.ledger.counters.get("double_reverse_c0_growing_edge_actions", 0) == 0
    if result is not None:
        assert result.intact()
        row = _literal_rows({213})[213]
        digits = _lsd_prefix(row, result.current_start + len(result.current))
        assert result.current == digits[result.current_start :]
