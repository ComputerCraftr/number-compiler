"""Exact low-bit receiving from an authenticated Mahler odd-run source."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.fields.cyclic_normalized import (
    cyclic_normalized_residue,
)
from number_compiler.arithmetic.fields.two_adic import v2_positive
from number_compiler.sequences.antihydra.mahler_harmonic_ring import (
    MahlerFixedOddHarmonicRing,
)


def test_centered_source_cuts_match_literal_evolution() -> None:
    for source in range(1, 500, 2):
        ring = MahlerFixedOddHarmonicRing.from_source(source)
        limit = v2_positive(abs(ring.defect))
        current = source
        for steps in range(limit + 1):
            for bits in (0, 1, 5, 19, 41):
                assert ring.binary_residue_at(bits, steps) == current % (1 << bits)
            current = (3 * current + (current & 1)) // 2
        with pytest.raises(ValueError, match="valuation guard"):
            ring.binary_residue_at(12, limit + 1)


def test_zero_defect_cycles_and_astronomical_extent() -> None:
    horizon = 10**100 + 23
    for source, period, gain, offset in ((1, 1, 3, -1), (1, 2, 3, 1)):
        for steps in (horizon, horizon + 1):
            phase = steps % period
            # Collatz 1 -> 2 -> 1. The other source is the fixed H = 1.
            prefix_gain = 3 if phase else 1
            prefix_offset = 1 if phase else 0
            expected = 2 if period == 2 and phase else source
            assert (
                cyclic_normalized_residue(
                    source=source,
                    period=period,
                    gain=gain,
                    offset=offset,
                    steps=steps,
                    bits=96,
                    prefix_gain=prefix_gain,
                    prefix_offset=prefix_offset,
                )
                == expected
            )


def test_source_mutation_and_precision_are_rejected() -> None:
    ring = MahlerFixedOddHarmonicRing.from_source(7)
    object.__setattr__(ring, "defect", ring.defect + 2)
    with pytest.raises(ValueError, match="certificate was changed"):
        ring.binary_residue_at(8, 1)
    ring = MahlerFixedOddHarmonicRing.from_source(7)
    with pytest.raises(ValueError, match="precision"):
        ring.binary_residue_at(4097, 1)
    with pytest.raises(ValueError, match="steps"):
        ring.binary_residue_at(8, -1)
