"""Independent literal controls for the source-conditioned suffix closure."""

from __future__ import annotations

import sys
from random import Random

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.dyadic_residue import _two_ticks
from number_compiler.sequences.double_reverse.suffix_return_miter import (
    SuffixReturnCheck,
    SuffixReturnRefused,
    check_suffix_return,
)

pytestmark = pytest.mark.validation


def _literal_sources(ticks: set[int]) -> dict[int, str]:
    old_limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        value = 1
        result = {}
        for tick in range(max(ticks) + 1):
            word = str(value)
            if tick in ticks:
                result[tick] = word
            if tick < max(ticks):
                value = 2 * int(word[::-1])
        return result
    finally:
        sys.set_int_max_str_digits(old_limit)


def _inlet(word: str, width: int = 425) -> bytes:
    return bytes(int(digit) for digit in word[-width:][::-1])


def _check(
    ledger: ResourceLedger,
    inlet: bytes,
    *,
    period: int = 576,
    demand: int = 417,
    max_states: int = 32,
    max_edges: int = 100_000,
    max_passes: int = 4,
    max_cells: int = 8_388_608,
) -> SuffixReturnCheck:
    return check_suffix_return(
        ledger,
        inlet,
        period=period,
        demand=demand,
        max_states=max_states,
        max_edges=max_edges,
        max_passes=max_passes,
        max_cells=max_cells,
    )


def test_clipped_transfers_preserve_every_demanded_boundary_cell() -> None:
    rng = Random(240)
    context, demand = 25, 17
    cut = demand - 2
    for quiet in (0, 1):
        for _ in range(1000):
            source = bytes(rng.randrange(10) for _ in range(context))
            exterior = rng.randrange(10)
            full = _two_ticks(source + bytes((exterior,)), quiet, context + 1 - quiet)
            partial = _two_ticks(
                source[cut - 2 :] + bytes((exterior,)),
                quiet,
                context + 1 - quiet - cut + 2,
            )[2:]
            assert partial == full[cut:]


def test_suffix_miter_checks_all_exteriors_and_literal_intermediate_returns() -> None:
    ticks = {9967, 10543, 11119, 11695}
    rows = _literal_sources(ticks)
    assert [len(rows[tick]) for tick in sorted(ticks)] == [4983, 5271, 5559, 5847]
    source = _inlet(rows[9967])
    assert source[414] == 6
    ledger = ResourceLedger(max_nodes=4000)
    result = _check(ledger, source)
    assert (result.period, result.projected_digits, result.quiet_first) == (576, 417, 0)
    assert (result.passes, result.edges, result.maximum_phase_states) == (2, 11690, 11)
    assert result.symbolic_pair_transfers == 2 * (result.edges + 2 * 144)
    assert result.transfer_cells < 1_200_000
    assert result.workspace_bytes_reserved <= 24_000
    assert ledger.peak_nodes == (result.workspace_bytes_reserved + 7) // 8
    assert ledger.nodes == ledger.entries == 0
    for tick in ticks:
        assert _inlet(rows[tick])[:417] == source[:417]
    assert rows[9967][:415] != rows[10543][:415]
    assert rows[9967][:415] != rows[11119][:415]
    assert rows[9967][:415] == rows[11695][:415]


def test_suffix_miter_refuses_false_alias_and_enforces_work_guards() -> None:
    rows = _literal_sources({9729, 9967, 11457})
    first = _inlet(rows[9967])
    altered = first[:414] + bytes(((first[414] + 1) % 10,)) + first[415:]
    for inlet, options in (
        (altered, {}),
        (_inlet(rows[9729]), {"period": 1728, "demand": 415}),
        (first, {"max_states": 1}),
        (first, {"max_edges": 9}),
        (first, {"max_passes": 1}),
        (first, {"max_cells": 100}),
    ):
        ledger = ResourceLedger()
        with pytest.raises(SuffixReturnRefused):
            _check(ledger, inlet, **options)
        assert ledger.nodes == ledger.entries == 0
    assert rows[9729][-415:] == rows[11457][-415:]
    assert rows[9729][-416] != rows[11457][-416]
    ledger = ResourceLedger(max_nodes=1)
    with pytest.raises(BlockContextBudgetExceeded):
        _check(ledger, first)
    assert ledger.nodes == ledger.entries == 0
