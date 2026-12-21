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


def _literal_rows(ticks: set[int]) -> dict[int, str]:
    """Compute canonical physical rows using integer reversal and multiplication."""
    old_limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        value = 1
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
        current = owner.ledger.counters.get(counter, 0)
        assert current > previous, f"growing-edge action was not exercised at {target}"
        previous = current
