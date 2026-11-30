"""Explicit slow/reference special-number oracles.

Nothing under this namespace is imported by the production sequence compiler or
by the package root.  These APIs exist only for differential tests, research,
and release audits.  Importing this namespace is an explicit opt-in to bounded
carrier enumeration or recurrence-equivalent reference arithmetic.
"""

from devtools.experiments.power_numbers.special_binary_jump import (
    SpecialBinaryJumpApplication,
    SpecialBinaryJumpProgram,
    build_fermat_binary_jump,
    build_mersenne_binary_jump,
    fermat_radix_orbit_representative,
    mersenne_sign_representative,
)
from devtools.experiments.power_numbers.special_digit_power import (
    DigitPowerProjectionResult,
    lucas_lehmer_digit_field,
    pepin_digit_field,
)
from devtools.experiments.power_numbers.special_power_reference import (
    SpecialPowerApplication,
    apply_special_power_fold,
    apply_special_power_reference,
    bounded_binary_target_jump,
)
from devtools.experiments.power_numbers.special_primality import (
    LucasLehmerResult,
    PepinResult,
    lucas_lehmer_test,
    pepin_test,
)
from devtools.verification.oracles.bounded_filtration import (
    bounded_candidate_image_filtration,
)

__all__ = [
    "DigitPowerProjectionResult",
    "LucasLehmerResult",
    "PepinResult",
    "SpecialBinaryJumpApplication",
    "SpecialBinaryJumpProgram",
    "SpecialPowerApplication",
    "apply_special_power_fold",
    "apply_special_power_reference",
    "bounded_binary_target_jump",
    "bounded_candidate_image_filtration",
    "build_fermat_binary_jump",
    "build_mersenne_binary_jump",
    "fermat_radix_orbit_representative",
    "lucas_lehmer_digit_field",
    "lucas_lehmer_test",
    "mersenne_sign_representative",
    "pepin_digit_field",
    "pepin_test",
]
