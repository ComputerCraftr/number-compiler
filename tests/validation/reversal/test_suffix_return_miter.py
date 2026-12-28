"""Independent literal controls for the source-conditioned suffix closure."""

from __future__ import annotations

from random import Random

import pytest

from number_compiler.arithmetic.automata.bounded_return import (
    SuffixReturnCheck,
    SuffixReturnRefused,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture
from number_compiler.sequences.double_reverse.suffix_return_miter import (
    check_suffix_return,
)
from tests.validation.reversal.test_reflected_boundary_closure import (
    literal_snapshots,
    low_digits,
)

pytestmark = pytest.mark.validation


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
            full = two_tick_aperture(
                source + bytes((exterior,)), quiet, context + 1 - quiet
            )
            partial = two_tick_aperture(
                source[cut - 2 :] + bytes((exterior,)),
                quiet,
                context + 1 - quiet - cut + 2,
            )[2:]
            assert partial == full[cut:]


def test_smallest_supported_demand_has_a_closed_return() -> None:
    inlet = bytes((8, 6, 5, 3, 6, 0, 3))
    ledger = ResourceLedger()
    result = _check(ledger, inlet, period=24, demand=3)
    assert result.period == 24 and result.projected_digits == 3
    assert ledger.nodes == ledger.entries == 0


def test_suffix_miter_checks_all_exteriors_and_literal_intermediate_returns() -> None:
    ticks = {9967, 10543, 11119, 11695}
    rows = literal_snapshots(1, ticks | {9968, 10544})
    assert [len(rows[tick]) for tick in sorted(ticks)] == [4983, 5271, 5559, 5847]
    source = low_digits(rows[9967], 425)
    assert source[414] == 6
    ledger = ResourceLedger(max_nodes=4000)
    result = _check(ledger, source)
    assert (result.period, result.projected_digits, result.quiet_first) == (576, 417, 0)
    assert (result.passes, result.edges, result.maximum_phase_states) == (2, 2338, 11)
    assert result.symbolic_pair_transfers == 2 * (result.edges + 2 * 144)
    assert result.transfer_cells < 1_200_000
    assert result.workspace_bytes_reserved <= 24_000
    assert ledger.peak_nodes == (result.workspace_bytes_reserved + 7) // 8
    assert ledger.nodes == ledger.entries == 0
    for tick in ticks:
        assert low_digits(rows[tick], 425)[:417] == source[:417]
    assert rows[9967][:415] != rows[10543][:415]
    assert rows[9967][:415] != rows[11119][:415]
    assert rows[9967][:415] == rows[11695][:415]
    # The opposite physical rail does not have this 576-tick return.
    even_first = low_digits(rows[9968], 416)
    even_following = low_digits(rows[10544], 416)
    assert even_first[:84] == even_following[:84]
    assert even_first[84] != even_following[84]


def test_suffix_miter_refuses_false_alias_and_enforces_work_guards() -> None:
    rows = literal_snapshots(1, {9729, 9967, 11457})
    first = low_digits(rows[9967], 425)
    altered = first[:414] + bytes(((first[414] + 1) % 10,)) + first[415:]
    for inlet, options in (
        (altered, {}),
        (low_digits(rows[9729], 425), {"period": 1728, "demand": 415}),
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


def test_work_callback_reports_success_and_refused_transfer_work() -> None:
    inlet = low_digits(literal_snapshots(1, {9967})[9967], 425)
    for edge_limit in (9, 100_000):
        calls: list[tuple[int, int, int]] = []
        ledger = ResourceLedger()

        def capture(
            edges: int,
            transfers: int,
            cells: int,
            target: list[tuple[int, int, int]] = calls,
        ) -> None:
            target.append((edges, transfers, cells))

        def check(owner: ResourceLedger, limit: int) -> SuffixReturnCheck:
            return check_suffix_return(
                owner,
                inlet,
                period=576,
                demand=417,
                max_states=32,
                max_edges=limit,
                max_passes=4,
                max_cells=8_388_608,
                on_work=capture,
            )

        if edge_limit == 9:
            with pytest.raises(SuffixReturnRefused):
                check(ledger, edge_limit)
            assert len(calls) == 1
            edges, transfers, cells = calls[0]
            assert edges == 9
            # Each edge executes two transfers. Four visited quartet phases
            # also execute two reference transfers each before refusal.
            assert transfers == 2 * edges + 2 * 4
            assert cells > 0
        else:
            result = check(ledger, edge_limit)
            assert calls == [
                (result.edges, result.symbolic_pair_transfers, result.transfer_cells)
            ]
        assert ledger.nodes == ledger.entries == 0
