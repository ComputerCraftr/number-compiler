"""Native action receipts preserve the units of execution metrics."""

from number_compiler.arithmetic.carry import native_reverse_actions
from number_compiler.arithmetic.carry.native_reverse_actions import PairWork
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.temporal_diagnostics import (
    collect_temporal_diagnostics_snapshot,
)
from tests.support.private_attributes import private_test_attribute


def test_q19_native_tile_peak_is_maximum_across_action_receipts() -> None:
    ledger = ResourceLedger()
    record = private_test_attribute(native_reverse_actions, "_record_pair_work")
    assert callable(record)
    for size, table_size in ((50, 10), (15, 5), (80, 12)):
        record(
            ledger,
            PairWork(
                states=1,
                bands=1,
                joins=0,
                pulls=1,
                births=0,
                table_bytes=table_size,
                tile_attempts=1,
                tile_actions=1,
                tile_cores=1,
                tile_peak_bytes=size,
            ),
        )
    assert ledger.counters["native_pair_tile_peak_bytes"] == 80
    assert ledger.counters["native_pair_tile_actions"] == 3
    assert ledger.counters["native_pair_states"] == 3
    assert ledger.counters["native_pair_births"] == 0
    assert ledger.counters["native_pair_table_peak_bytes"] == 12
    assert "native_pair_table_bytes" not in ledger.counters


def test_native_reverse_work_includes_only_published_receipts() -> None:
    ledger = ResourceLedger()
    assert (
        collect_temporal_diagnostics_snapshot(ledger).construction.native_reverse_work
        is None
    )
    ledger.bump("native_diagonal_tiles", 7)
    ledger.bump("native_pair_tile_peak_bytes", 12)
    ledger.bump("native_spatial_root_hits", 3)
    ledger.bump("native_unrelated_counter", 42)
    before = dict(ledger.counters)
    record = collect_temporal_diagnostics_snapshot(ledger)
    assert record.construction.native_reverse_work == (
        ("native_diagonal_tiles", 7),
        ("native_pair_tile_peak_bytes", 12),
        ("native_spatial_root_hits", 3),
    )
    assert ledger.counters == before
