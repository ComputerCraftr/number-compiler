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


def test_growing_signed_jet_across_lane_precision_and_astronomical_coordinates() -> (
    None
):
    from number_compiler.arithmetic.polynomials.primary_jet import primary_jet_pair
    from number_compiler.sequences.xor_rev8.growing_hermite import growing_hermite

    rng = random.Random(42)
    for width in (2, 3, 7, 20, 255, 256, 257, 1024):
        seed = (1 << (3 * (width - 1))) | rng.getrandbits(3 * (width - 1)) | 4
        source = issue_growing_cartier(seed)
        assert source is not None
        ledger = ResourceLedger()
        owner = ledger.register("growing-jet-control", "observer-scratch")
        for index in (0, 1, 5, 100, 2**1024 + 17):
            for start, count in (
                (0, 4),
                (3, 129),
                (index // 3, 512),
                (max(0, index + width - 3), 16),
            ):
                expected = primary_jet_pair(
                    source.band(index, start, count, ledger), 16
                )
                assert (
                    growing_hermite(source, index, start, count, ledger, owner)
                    == expected
                )
        assert ledger.nodes == ledger.entries == 0


def test_pointed_boundary_partition_matches_all_requested_kernels() -> None:
    from number_compiler.sequences.xor_rev8.growing_cartier import issue_growing_cartier

    source = issue_growing_cartier(int("5040201506040204", 8))
    assert source is not None
    ledger = ResourceLedger()
    needed = tuple(
        dict.fromkeys(root for group in source.receiving_inlets() for root, _ in group)
    )
    time = (1 << 1024) + 251
    start, active = 31, 4096
    kernels = source.coefficient_kernels(time, start, active, ledger, needed)
    origin = start - source.width + 1
    # Independent pointed read through the original labelled graph. This
    # samples both ends and interior coefficients, never uses the quotient.
    for root in needed:
        for i in (0, 1, 7, 63, 101, 1023, 2048, 4095):
            position = origin + i
            state = root
            t, p = time, position
            while t or p:
                state = source.transitions[state][2 * (t & 1) + (p & 1)]
                t >>= 1
                p >>= 1
            assert (kernels[root] >> (8 * i)) & 255 == source.outputs[state]
    assert (
        ledger.counters["xor_rev8_growing_cartier_boundary_classes"]
        < ledger.counters["xor_rev8_growing_cartier_boundary_rows"]
    )
