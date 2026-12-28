"""Exact exterior-threshold quotient and early physical source returns."""

from __future__ import annotations

from random import Random

from number_compiler.arithmetic.automata.bounded_return import (
    SuffixReturnCheck,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    c0_pointed_aperture,
)
from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture
from number_compiler.sequences.double_reverse.packed_c0_aperture import (
    issue_packed_c0_aperture,
)
from number_compiler.sequences.double_reverse.suffix_return_miter import (
    check_suffix_return,
)


def test_exterior_threshold_classes_cover_all_ten_digits() -> None:
    """The miter's exact first-transfer width discards exterior low bits."""
    comparisons = 0
    for left in range(10):
        for center in range(10):
            for quiet in (0, 1):
                for edge in (1, 8):
                    for exterior in range(10):
                        source = bytes((edge, left, center, exterior))
                        representative = 0 if exterior < 5 else 5
                        expected = source[:-1] + bytes((representative,))
                        width = len(source) - quiet
                        assert two_tick_aperture(source, quiet, width) == (
                            two_tick_aperture(expected, quiet, width)
                        )
                        comparisons += 1
    assert comparisons == 4000
    # A wider request exposes the exterior low digit and is not covered by
    # the quotient. The miter never requests this width for quiet == 1.
    assert two_tick_aperture(bytes((1, 0, 0, 0)), 1, 4) != (
        two_tick_aperture(bytes((1, 0, 0, 1)), 1, 4)
    )


def test_threshold_classes_preserve_long_source_contexts() -> None:
    random = Random(61443)
    for _ in range(200):
        source = bytes(random.randrange(10) for _ in range(random.randrange(3, 120)))
        for quiet in (0, 1):
            width = len(source) - quiet
            for exterior in range(10):
                extended = source[:-1] + bytes((exterior,))
                representative = source[:-1] + bytes((0 if exterior < 5 else 5,))
                assert two_tick_aperture(extended, quiet, width) == two_tick_aperture(
                    representative, quiet, width
                )


def _check(
    ledger: ResourceLedger, inlet: bytes, period: int, demand: int
) -> SuffixReturnCheck:
    return check_suffix_return(
        ledger,
        inlet,
        period=period,
        demand=demand,
        max_states=32,
        max_edges=16_000,
        max_passes=3,
        max_cells=8 * 1024 * 1024,
    )


def test_even_entry_retains_79_and_80_digits_under_distinct_returns() -> None:
    ledger = ResourceLedger(10_000, 20_000)
    issued = c0_pointed_aperture(
        1,
        1286,
        88,
        max_steps=4096,
        max_state_bits=4096,
        ledger=ledger,
        retain_source=True,
    )
    assert issued is not None
    assert (issued.source_generation, issued.source_width, len(issued.source_low)) == (
        1282,
        641,
        90,
    )
    short = _check(ledger, issued.source_low[:85], 144, 79)
    long = _check(ledger, issued.source_low, 432, 80)
    assert (short.period, short.projected_digits, short.quiet_first) == (144, 79, 1)
    assert (long.period, long.projected_digits, long.quiet_first) == (432, 80, 1)
    assert (short.passes, short.edges, short.maximum_phase_states) == (2, 1078, 12)
    assert (long.passes, long.edges, long.maximum_phase_states) == (2, 2056, 15)
    assert ledger.nodes == ledger.entries == 0


def test_odd_entry_retains_114_digits_under_576_tick_return() -> None:
    ledger = ResourceLedger(10_000, 20_000)
    source = issue_packed_c0_aperture(
        1,
        2623,
        max_steps=4096,
        max_state_bits=4096,
        ledger=ledger,
        retained_cells=252,
    )
    assert source is not None and source.digit_count >= 122
    assert source.mask_evaluations == 298_226
    inlet = bytes(source.digit(i) for i in range(122))
    value = 1
    for _ in range(2623):
        value = 2 * int(str(value)[::-1])
    assert inlet == bytes(map(int, str(value)[::-1][:122]))
    receipt = _check(ledger, inlet, 576, 114)
    assert (receipt.period, receipt.projected_digits, receipt.quiet_first) == (
        576,
        114,
        0,
    )
    assert (receipt.passes, receipt.edges, receipt.maximum_phase_states) == (
        2,
        3430,
        13,
    )
    assert ledger.nodes == ledger.entries == 0
