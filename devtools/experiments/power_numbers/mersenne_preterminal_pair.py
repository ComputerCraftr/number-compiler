"""Bounded Lucas--Lehmer reference using the exact penultimate root pair.

The source is acquired by the reference recurrence and every acquisition
squaring is counted. This developer-only query is not a terminal proof
provider for the production compiler.
"""

from __future__ import annotations

from dataclasses import dataclass

from devtools.experiments.power_numbers.special_power_monoid import (
    build_special_power_program,
)
from devtools.experiments.power_numbers.special_power_reference import (
    apply_special_power_reference,
)
from number_compiler.arithmetic.number_theory import is_prime_u64


@dataclass(frozen=True, slots=True)
class LucasLehmerPairResult:
    exponent: int
    penultimate_residue: int
    positive_root: int
    negative_root: int
    passes: bool
    source_squarings: int

    @property
    def reference_only(self) -> bool:
        return True


def lucas_lehmer_pair_reference(
    exponent: int, *, max_source_squarings: int
) -> LucasLehmerPairResult:
    """Acquire the canonical penultimate source and test its two target roots.

    For odd prime p, r = 2**((p+1)//2) satisfies r*r = 2 modulo
    M = 2**p-1. If M is prime these are its only roots of 2. When the
    actual Lucas--Lehmer source is a root, the last recurrence step is zero,
    and the Lucas--Lehmer criterion makes M prime. Thus the root pair gives
    the exact answer for this acquired orbit. Arbitrary residues modulo a
    composite M can have additional roots and are not accepted as sources.
    """
    if type(exponent) is not int or not 3 <= exponent < 1 << 64:
        raise ValueError("exponent must be an odd unsigned 64-bit prime")
    if type(max_source_squarings) is not int or max_source_squarings < 0:
        raise ValueError("max_source_squarings must be a nonnegative integer")
    steps = exponent - 3
    if steps > max_source_squarings:
        raise ValueError("penultimate source exceeds max_source_squarings")
    if not exponent & 1 or not is_prime_u64(exponent):
        raise ValueError("exponent must be an odd unsigned 64-bit prime")

    modulus = (1 << exponent) - 1
    program = build_special_power_program("mersenne", exponent, steps)
    source = apply_special_power_reference(program, 4)
    if (
        source.family != "mersenne"
        or source.parameter != exponent
        or source.steps != steps
        or source.source != 4
        or source.nonlinear_squarings != steps
        or not 0 <= source.value < modulus
    ):
        raise ValueError("penultimate source is inconsistent with its acquisition")
    positive_root = 1 << ((exponent + 1) // 2)
    negative_root = modulus - positive_root
    return LucasLehmerPairResult(
        exponent=exponent,
        penultimate_residue=source.value,
        positive_root=positive_root,
        negative_root=negative_root,
        passes=source.value in (positive_root, negative_root),
        source_squarings=source.nonlinear_squarings,
    )
