"""Demand one normalized low-bit cut from existing Collatz source guards."""

from __future__ import annotations

from number_compiler.arithmetic.fields.cyclic_normalized import (
    cyclic_normalized_residue,
)
from number_compiler.arithmetic.fields.two_adic import v2_positive
from number_compiler.sequences.collatz.admission.cycle import fixed_cycle_target
from number_compiler.sequences.collatz.carry_boundary.border_harmonic_ring import (
    ConstantTail6305Ring,
    PeriodicTail6305Ring,
)


def certified_cyclic_normalized_residue(
    source: int, steps: int, bits: int
) -> int | None:
    """Receive an exact normalized state or leave a foreign source to its owner.

    The sink cycle uses the existing physical-cycle admission. The 6305 case
    obtains one fixed tail from the source and authenticates its full return.
    Steps count normalized odd/even actions, rather than physical CLI ticks.
    """
    if type(source) is not int or source <= 0:
        raise ValueError("Collatz source must be a positive integer")
    if type(steps) is not int or steps < 0:
        raise ValueError("normalized steps must be a nonnegative integer")
    if type(bits) is not int or not 0 <= bits <= 4096:
        raise ValueError("binary precision outside supported budget")
    if source <= 2:
        digits = (1,) if source == 1 else (0, 1)
        if fixed_cycle_target(digits, 0) != source:
            raise ArithmeticError("Collatz cycle admission changed its source")
        phase = steps % 2
        odd = source & 1
        return cyclic_normalized_residue(
            source=source,
            period=2,
            gain=3,
            offset=1 if odd else 2,
            steps=steps,
            bits=bits,
            prefix_gain=3 if phase and odd else 1,
            prefix_offset=1 if phase and odd else 0,
        )
    if source.bit_length() > 4096 or source % 10 != 3:
        return None
    try:
        tail = ConstantTail6305Ring.from_source(source).tail
        ring = PeriodicTail6305Ring.from_source(source, (tail,))
    except ValueError:
        return None
    if ring.defect and steps > v2_positive(abs(ring.defect)):
        return None
    return ring.binary_residue_at(bits, steps)
