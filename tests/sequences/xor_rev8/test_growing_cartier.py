"""Independent arithmetic controls for the growing octal source kernel."""

import random

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.growing_cartier import issue_growing_cartier
from tests.sequences.xor_rev8.literal import xor_oct_step


def test_growing_kernel_from_both_orientations_and_odd_even_anchors() -> None:
    rng = random.Random(42)
    for width in range(2, 8):
        for leading in (1, 4, 5):
            low = 4 + width % 4
            seed = (leading << (3 * (width - 1))) | low
            seed |= rng.randrange(1 << (3 * (width - 2))) << 3
            source = issue_growing_cartier(seed)
            assert source is not None
            value = seed
            ledger = ResourceLedger()
            for tick in range(18):
                assert source.bit_length(tick) == value.bit_length()
                for start in (0, tick // 2, tick + width - 2):
                    count = 7
                    literal = tuple(
                        (value >> (3 * (start + i))) & 7 for i in range(count)
                    )
                    before = ledger.counters.get(
                        "xor_rev8_growing_cartier_kernel_blocks", 0
                    )
                    assert source.band(tick, start, count, ledger) == literal
                    after = ledger.counters["xor_rev8_growing_cartier_kernel_blocks"]
                    assert 1 <= after - before <= 2
                value = xor_oct_step(value, 2)


def test_guard_refuses_wrong_source_ports() -> None:
    for octal in ("0", "1", "25", "36", "71", "77"):
        assert issue_growing_cartier(int(octal, 8)) is None
