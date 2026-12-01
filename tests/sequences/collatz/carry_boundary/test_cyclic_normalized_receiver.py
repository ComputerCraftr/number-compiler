"""Source-bound changing-tail normalized phases preserve Collatz gain."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.fields.two_adic import v2_positive
from number_compiler.sequences.collatz.carry_boundary.border_harmonic_ring import (
    ConstantTail6305Ring,
    PeriodicTail6305Ring,
)


def _source(motif: tuple[int, ...], copies: int) -> int:
    residue, modulus = PeriodicTail6305Ring.guard_residue(motif, copies)
    return residue + modulus * ((3 - residue) * pow(modulus, -1, 5) % 5)


@pytest.mark.parametrize("motif", ((0, 1), (1, 2), (2, 4), (1, 2, 1), (1, 0, 3)))
def test_all_admitted_phases_match_literal(motif: tuple[int, ...]) -> None:
    for copies in (2, 3, 8, 12):
        source = _source(motif, copies)
        ring = PeriodicTail6305Ring.from_source(source, motif)
        assert ring.gain == 9 ** len(motif)
        limit = v2_positive(abs(ring.defect))
        current = source
        for steps in range(limit + 1):
            for bits in (0, 1, 7, 33):
                assert ring.binary_residue_at(bits, steps) == current % (1 << bits)
            current = (3 * current + 1) // 2 if current & 1 else current // 2
        with pytest.raises(ValueError, match="valuation guard"):
            ring.binary_residue_at(8, limit + 1)


def test_source_mutation_and_changed_motif_are_rejected() -> None:
    motif = (1, 2)
    source = _source(motif, 3)
    with pytest.raises(ValueError):
        PeriodicTail6305Ring.from_source(source, (2, 1))
    ring = PeriodicTail6305Ring.from_source(source, motif)
    object.__setattr__(ring, "gain", ring.gain + 2)
    with pytest.raises(ValueError, match="certificate was changed"):
        ring.binary_residue_at(8, 2)


def test_source_selector_sink_cycle_and_bounded_refusal() -> None:
    from number_compiler.sequences.collatz.carry_boundary.cyclic_receiving import (
        certified_cyclic_normalized_residue,
    )

    for source in (1, 2):
        for steps in (0, 1, 2, 3, 10**100 + 23):
            expected = source if steps % 2 == 0 else 3 - source
            assert certified_cyclic_normalized_residue(source, steps, 96) == expected
    residue, modulus = ConstantTail6305Ring.guard_residue(2, 8)
    source = residue + modulus * ((3 - residue) * pow(modulus, -1, 5) % 5)
    ring = ConstantTail6305Ring.from_source(source)
    current = source
    for steps in range(v2_positive(abs(ring.defect)) + 1):
        assert certified_cyclic_normalized_residue(source, steps, 30) == current % (
            1 << 30
        )
        current = (3 * current + 1) // 2 if current & 1 else current // 2
    object.__setattr__(ring, "tail", 1)
    with pytest.raises(ValueError, match="certificate was changed"):
        ring.binary_residue_at(30, 1)
    assert certified_cyclic_normalized_residue(source, 10**100, 30) is None
    assert certified_cyclic_normalized_residue(7, 12, 30) is None
    assert certified_cyclic_normalized_residue(1 << 4096, 1, 30) is None
