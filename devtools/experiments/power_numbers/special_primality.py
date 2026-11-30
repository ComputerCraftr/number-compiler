"""Recurrence-equivalent Fermat/Mersenne primality reference oracles.

This module is deliberately outside the production import graph.  It exists for
bounded differential validation only.  The scalable release path must use
``special_terminal_threshold`` and must never import this module.
"""

from __future__ import annotations

from dataclasses import dataclass

from devtools.experiments.power_numbers.special_power_monoid import (
    build_special_power_program,
)
from devtools.experiments.power_numbers.special_power_reference import (
    apply_special_power_fold,
)
from number_compiler.arithmetic.contracts.input_validation import (
    require_integer,
)
from number_compiler.sequences.power_numbers.numbers import (
    FermatNumberSpec,
    mersenne_number,
)


@dataclass(frozen=True, slots=True)
class PepinResult:
    index: int
    modulus_bits: int
    squarings: int
    residue: int
    passes: bool
    operator_compositions: int = 0
    raw_specialization_squarings: int = 0
    powered_image_classes: int = 0


def pepin_test(index: int, *, base: int = 3) -> PepinResult:
    index, base = int(index), int(base)
    if index < 1 or base <= 1:
        raise ValueError((index, base))
    spec = FermatNumberSpec(index)
    modulus = spec.materialize()
    squarings = spec.exponent - 1
    program = build_special_power_program("fermat", index, squarings)
    application = apply_special_power_fold(program, base % modulus)
    if application.nonlinear_squarings != squarings:
        raise AssertionError((application.nonlinear_squarings, squarings))
    return PepinResult(
        index,
        spec.bit_length,
        squarings,
        application.value,
        application.target,
        program.construction_compositions,
        application.nonlinear_squarings,
        program.prime_domain_image_classes(),
    )


@dataclass(frozen=True, slots=True)
class PepinHalfAngleResult:
    index: int
    acquisition_squarings: int
    avoided_terminal_squarings: int
    passes: bool


def _odd_half_angle(value: int, width: int) -> bool:
    """Recognize the signed shifts of the two half-width patterns."""
    half_width = width // 2
    half_radix = 1 << half_width
    modulus = (1 << width) + 1
    for magnitude in (value, modulus - value):
        if magnitude == 0:
            continue
        shift = (magnitude & -magnitude).bit_length() - 1
        if shift < half_width and magnitude >> shift in (
            half_radix - 1,
            half_radix + 1,
        ):
            return True
    return False


def pepin_half_angle_reference(
    index: int, *, max_squarings: int
) -> PepinHalfAngleResult:
    """Acquire the base-three prefix and decide without replaying the tail.

    For width W=2**index, the generator 2**(W/4)*(2**(W/2)-1)
    squares to 2 modulo 2**W+1. Its 2W distinct odd powers all reach
    -1 after index+1 squarings. Their canonical residues are the signed
    shifts tested above. On a prime field they exhaust the roots of
    X**(2W)+1 by its degree, so a mismatch for the actual Pépin source
    rules out primality. A match supplies the exact terminal congruence.
    """
    index = require_integer(index, "Fermat index", 2)
    max_squarings = require_integer(max_squarings, "Pépin acquisition squarings", 0)
    if index >= (max_squarings + index + 2).bit_length():
        raise ValueError("Pépin source exceeds acquisition squaring budget")
    width = 1 << index
    source_level = width - index - 2
    program = build_special_power_program("fermat", index, source_level)
    source = apply_special_power_fold(program)
    return PepinHalfAngleResult(
        index,
        source.nonlinear_squarings,
        index + 1,
        _odd_half_angle(source.value, width),
    )


@dataclass(frozen=True, slots=True)
class LucasLehmerResult:
    exponent: int
    modulus_bits: int
    iterations: int
    residue: int
    passes: bool
    operator_compositions: int = 0
    raw_specialization_squarings: int = 0
    powered_image_classes: int = 0


def lucas_lehmer_test(exponent: int) -> LucasLehmerResult:
    p = int(exponent)
    if p < 2:
        raise ValueError(p)
    modulus = mersenne_number(p)
    if p == 2:
        return LucasLehmerResult(p, p, 0, 0, True, 0, 0, 3)
    iterations = p - 2
    program = build_special_power_program("mersenne", p, iterations)
    application = apply_special_power_fold(program, 4 % modulus)
    return LucasLehmerResult(
        p,
        p,
        iterations,
        application.value,
        application.target,
        program.construction_compositions,
        application.nonlinear_squarings,
        program.prime_domain_image_classes(),
    )


__all__ = [
    "LucasLehmerResult",
    "PepinHalfAngleResult",
    "PepinResult",
    "lucas_lehmer_test",
    "pepin_half_angle_reference",
    "pepin_test",
]
