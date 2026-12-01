"""Native action receipts preserve the units of execution metrics."""

from number_compiler.arithmetic.carry.native_reverse_actions import (
    PairWork,
    _record_pair_work,
)
from number_compiler.resources.ledger import ResourceLedger


def test_q19_native_tile_peak_is_maximum_across_action_receipts() -> None:
    ledger = ResourceLedger()
    for size, table_size in ((50, 10), (15, 5), (80, 12)):
        _record_pair_work(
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
