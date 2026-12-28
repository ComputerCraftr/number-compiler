"""Literal controls for a selected, source-bound finite suffix return."""

from dataclasses import replace

import pytest

from number_compiler.arithmetic.automata.bounded_return import (
    SuffixReturnCheck,
    SuffixReturnRefused,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.suffix_return_miter import (
    check_suffix_return,
    select_suffix_return,
)


def _issued(capture_offset: int | None = None) -> tuple[bytes, SuffixReturnCheck]:
    inlet = bytes((8, 6, 5, 3, 6, 0, 3))
    ledger = ResourceLedger()
    checked = check_suffix_return(
        ledger,
        inlet,
        period=24,
        demand=3,
        max_states=32,
        max_edges=10_000,
        max_passes=4,
        max_cells=100_000,
        capture_offset=capture_offset,
    )
    assert ledger.nodes == ledger.entries == 0
    return inlet, checked


def _physical() -> list[bytes]:
    value = 3063568
    result: list[bytes] = []
    for _ in range(27):
        result.append(bytes(int(digit) for digit in reversed(str(value))))
        value = 2 * int(str(value)[::-1])
    return result


@pytest.mark.parametrize("offset", (0, 2, 4, 10, 22))
def test_capture_matches_physical_successor_and_cyclic_predecessor(offset: int) -> None:
    inlet, checked = _issued(offset)
    assert checked.selection is not None
    selection = checked.selection
    rows = _physical()
    assert selection.offset == offset
    assert selection.current == rows[offset][:3]
    assert selection.previous == rows[(offset - 2) % 24][:3]
    assert selection.previous_requires_return == (offset == 0)
    assert checked.binding_bytes_checked == len(inlet)


@pytest.mark.parametrize("offset", (0, 2, 4, 10, 22, 24, 26))
def test_distinct_residuals_are_source_bound_and_charge_each_transfer(
    offset: int,
) -> None:
    inlet, checked = _issued()
    rows = _physical()
    calls: list[tuple[int, int, int]] = []
    ledger = ResourceLedger()
    selected = select_suffix_return(
        ledger,
        inlet,
        checked,
        offset=offset,
        max_cells=100_000,
        on_work=lambda edges, transfers, cells: calls.append((edges, transfers, cells)),
    )
    assert selected.current == rows[offset][:3]
    expected_previous = (offset - 2) if offset else 22
    assert selected.previous == rows[expected_previous][:3]
    assert selected.previous_requires_return == (offset == 0)
    assert selected.binding_bytes_checked == len(inlet)
    assert calls == [(0, selected.symbolic_pair_transfers, selected.transfer_cells)]
    assert selected.transfer_cells <= selected.symbolic_pair_transfers * (
        2 * len(inlet) + 1
    )
    assert ledger.nodes == ledger.entries == 0


def test_mutated_inlet_and_receipt_refuse_before_use() -> None:
    inlet, checked = _issued()
    changed = inlet[:3] + bytes(((inlet[3] + 1) % 10,)) + inlet[4:]
    for candidate, receipt, offset in (
        (changed, checked, 2),
        (inlet, replace(checked, period=28), 2),
        (inlet, replace(checked, projected_digits=4), 2),
        (inlet, replace(checked, quiet_first=1 - checked.quiet_first), 2),
        (inlet, checked, 1),
    ):
        ledger = ResourceLedger()
        with pytest.raises(ValueError):
            select_suffix_return(
                ledger, candidate, receipt, offset=offset, max_cells=100_000
            )
        assert ledger.nodes == ledger.entries == 0


def test_refused_work_reports_actual_transfers_and_releases_scratch() -> None:
    inlet, checked = _issued()
    calls: list[tuple[int, int, int]] = []
    ledger = ResourceLedger()
    with pytest.raises(SuffixReturnRefused, match="cell budget"):
        select_suffix_return(
            ledger,
            inlet,
            checked,
            offset=22,
            max_cells=30,
            on_work=lambda edges, transfers, cells: calls.append(
                (edges, transfers, cells)
            ),
        )
    assert len(calls) == 1
    assert calls[0][1] > 0 and 0 < calls[0][2] <= 30
    assert ledger.nodes == ledger.entries == 0
    with pytest.raises(SuffixReturnRefused, match="cell budget"):
        select_suffix_return(ledger, inlet, checked, offset=2, max_cells=0)
    assert ledger.nodes == ledger.entries == 0


def test_capture_rejects_invalid_residual_without_reservation() -> None:
    for offset in (-2, 1, 24):
        with pytest.raises(ValueError):
            _issued(offset)


def test_warm_reads_reuse_one_scratch_owner() -> None:
    inlet, checked = _issued()
    ledger = ResourceLedger()
    for offset in (2, 4, 6, 8, 10):
        select_suffix_return(ledger, inlet, checked, offset=offset, max_cells=100_000)
        assert ledger.owner_count == 1
        assert ledger.nodes == ledger.entries == 0
