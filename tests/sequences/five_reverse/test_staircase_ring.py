"""Cyclic and physical controls for the five-reversal staircase."""

from __future__ import annotations

from collections.abc import Callable
from typing import Never, cast

import pytest

from number_compiler.arithmetic.automata.staircase_ring import bounded_ring_terminal
from number_compiler.sequences.five_reverse.padded_edge import five_padded_cell
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _physical_source(rotation: int) -> int:
    word = "9876543210"
    motif = word[rotation:] + word[:rotation]
    return int(("512966670" + "3" * 40 + motif * 60 + "1")[::-1])


def _literal(seed: int, ticks: int) -> str:
    for _ in range(ticks):
        seed = 5 * int(str(seed)[::-1])
    return str(seed)[::-1]


def _forbid(*args: object, **kwargs: object) -> Never:
    pytest.fail("admitted staircase opened its endpoint")


@pytest.mark.parametrize("rotation", range(10))
@pytest.mark.parametrize("pairs", (8, 16, 32, 33, 63, 64))
def test_physical_ring_cuts_share_a_source_bound_terminal(
    rotation: int, pairs: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = _physical_source(rotation)
    expected = _literal(seed, 2 * pairs)
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    monkeypatch.setattr(FiveReverseTerm, "packed_value", _forbid)
    with FiveReverseTerm(seed, 2 * pairs, max_state_bits=10000) as term:
        assert term.read_digit_band(150, 15) == tuple(map(int, expected[150:165]))
        sheets = term.resource_ledger.counters.get(
            "reflected_strip_staircase_local_sheets", 0
        )
        assert term.read_digit_band(177, 13) == tuple(map(int, expected[177:190]))
        assert (
            term.resource_ledger.counters.get(
                "reflected_strip_staircase_local_sheets", 0
            )
            == sheets
        )
        assert term.resource_ledger.counters["reflected_strip_staircase_band_hits"] == 2


def test_reflected_inverse_and_signed_cutoff() -> None:
    raw = bytes(range(9, -1, -1))
    for pairs in range(65):
        word = bounded_ring_terminal(-pairs, inverse_checkpoint=True)
        assert word is not None
        assert raw == bytes(9 - word[(i - pairs) % 10] for i in range(10))
        raw = bytes(
            five_padded_cell(raw[(i - 2) % 10], raw[(i - 1) % 10], raw[i])
            for i in range(10)
        )
    assert bounded_ring_terminal(-33) is not None
    assert bounded_ring_terminal(-33, inverse_checkpoint=True) is not None
    assert bounded_ring_terminal(-65, inverse_checkpoint=True) is not None


def test_checkpoint_uses_only_the_uncovered_local_sheets(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.automata import staircase_ring

    original = cast(Callable[[bytes], bytes], vars(staircase_ring)["_backward"])
    calls = 0

    def counted(word: bytes) -> bytes:
        nonlocal calls
        calls += 1
        return original(word)

    monkeypatch.setattr(staircase_ring, "_backward", counted)
    assert bounded_ring_terminal(-33, inverse_checkpoint=True) is not None
    assert calls == 2
    assert bounded_ring_terminal(-65, inverse_checkpoint=True) is not None
    assert calls == 2


@pytest.mark.parametrize("mutation", (0, 49, 75, 648))
@pytest.mark.parametrize("ticks", (32, 66))
def test_changed_edge_or_periodic_join_uses_exact_fallback(
    mutation: int, ticks: int
) -> None:
    source = list(str(_physical_source(0))[::-1])
    source[mutation] = str((int(source[mutation]) + 1) % 10)
    seed = int("".join(source)[::-1])
    expected = _literal(seed, ticks)
    with FiveReverseTerm(seed, ticks, max_state_bits=10000) as term:
        assert term.read_digit_band(150, 15) == tuple(map(int, expected[150:165]))
        assert not term.resource_ledger.counters.get(
            "reflected_strip_staircase_band_hits"
        )


def test_nonperiodic_phase_and_boundary_cuts_preserve_fallback() -> None:
    seed = _physical_source(0)
    for ticks, start in ((32, 45), (32, 640), (130, 150)):
        expected = _literal(seed, ticks)
        with FiveReverseTerm(seed, ticks, max_state_bits=10000) as term:
            assert term.read_digit_band(start, 8) == tuple(
                map(int, expected[start : start + 8])
            )
            assert bool(
                term.resource_ledger.counters.get("reflected_strip_staircase_band_hits")
            ) == (ticks == 130)


def test_front_hermite_does_not_open_a_different_issued_staircase(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.five_reverse.staircase_ring import (
        FivePaddedStaircase,
    )

    monkeypatch.setattr(FivePaddedStaircase, "read", _forbid)
    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", _forbid)
    with FiveReverseTerm(_physical_source(0), 32, max_state_bits=10000) as term:
        assert term.read_spatial_hermite(150, 15) is None
