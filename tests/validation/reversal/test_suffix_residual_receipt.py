"""Physical controls for selected residuals of two checked C0 inlets."""

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.suffix_return_miter import (
    check_suffix_return,
    select_suffix_return,
)
from tests.validation.reversal.test_reflected_boundary_closure import (
    literal_snapshots,
    low_digits,
)

pytestmark = pytest.mark.validation


def test_even_and_odd_inlets_select_physical_residuals_and_parents() -> None:
    anchors = ((8710, 1728, 416, 434), (9967, 576, 417, 425))
    ticks = {
        anchor + offset + shift
        for anchor, period, _, _ in anchors
        for offset in (0, 2, 4, period - 2, period, period + 2)
        for shift in (-2, 0)
    }
    rows = literal_snapshots(1, ticks)
    for anchor, period, demand, context in anchors:
        inlet = low_digits(rows[anchor], context)
        ledger = ResourceLedger(max_nodes=4000)
        checked = check_suffix_return(
            ledger,
            inlet,
            period=period,
            demand=demand,
            max_states=32,
            max_edges=100_000,
            max_passes=4,
            max_cells=8_388_608,
        )
        assert checked.selection is None
        for offset in (0, 2, 4, period - 2, period, period + 2):
            selected = select_suffix_return(
                ledger,
                inlet,
                checked,
                offset=offset,
                max_cells=8_388_608,
            )
            assert selected.current == low_digits(rows[anchor + offset], demand)
            previous_tick = anchor + (period - 2 if offset == 0 else offset - 2)
            assert selected.previous == low_digits(rows[previous_tick], demand)
            assert selected.previous_requires_return == (offset == 0)
            assert selected.transfer_cells <= selected.symbolic_pair_transfers * (
                2 * context + 1
            )
            assert selected.binding_bytes_checked == context
            assert ledger.nodes == ledger.entries == 0
        for offset in (0, 2, period - 2):
            captured = check_suffix_return(
                ResourceLedger(max_nodes=4000),
                inlet,
                period=period,
                demand=demand,
                max_states=32,
                max_edges=100_000,
                max_passes=4,
                max_cells=8_388_608,
                capture_offset=offset,
            ).selection
            assert captured is not None
            assert captured.current == low_digits(rows[anchor + offset], demand)
            previous_tick = anchor + (period - 2 if offset == 0 else offset - 2)
            assert captured.previous == low_digits(rows[previous_tick], demand)
            assert captured.previous_requires_return == (offset == 0)
    # Closure certifies the cyclic parent after a complete return. It does not
    # certify the initial physical predecessor, which differs for this inlet.
    assert low_digits(rows[8708], 416) != low_digits(rows[8710 + 1728 - 2], 416)
