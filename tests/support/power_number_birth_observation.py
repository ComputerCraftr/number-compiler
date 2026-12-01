"""Bounded literal fold observations used by the power-number tests."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.carry.signed_weighted_carry import WideSignedCarryAction
from number_compiler.arithmetic.fields.walsh import WalshH5
from number_compiler.arithmetic.polynomials.primary_jet import (
    PrimaryJetAffineMorphism,
    primary_jet_from_digits,
)
from number_compiler.sequences.power_numbers.signed_fold import (
    demand_signed_birth_window,
)


def compose_last_four_source_tangents(
    tangents: tuple[PrimaryJetAffineMorphism, ...],
) -> PrimaryJetAffineMorphism:
    """Consume four supplied ``(2*X_t,B_t)`` actions modulo 16.

    The shared primary-jet affine algebra proves that their old-source kernel
    vanishes.  This consumer never derives an unknown ``B_t`` from a halo port;
    callers must supply exact forcing births from an independent source proof.
    """
    if type(tangents) is not tuple or len(tangents) != 4:
        raise ValueError("four chronological mod-16 source tangents are required")
    if any(
        type(action) is not PrimaryJetAffineMorphism
        or action.degree != 2
        or action.modulus != 16
        or any(coefficient & 1 for coefficient in action.kernel)
        for action in tangents
    ):
        raise ValueError("four even degree-two source tangents modulo 16 are required")
    result = PrimaryJetAffineMorphism.identity(degree=2, modulus=16)
    for action in tangents:
        result = result.then(action)
    if not result.source_annihilated:
        raise ArithmeticError(
            "four even primary kernels failed to annihilate the old jet"
        )
    return result


@dataclass(frozen=True, slots=True)
class FourBirthPrimaryObservation:
    """A proven affine *observation* over five exact consecutive fold sources.

    The forcing B_t is computed from the *actual next birth jet*, not inferred
    from unwrapped low-port masks.  This demonstrates the connection to the
    nilpotent consumer while exposing exactly what an efficient source
    publisher still needs to construct.
    """

    result: PrimaryJetAffineMorphism
    endpoint_birth_jet: tuple[int, int]
    forcing_offsets: tuple[tuple[int, int], ...]
    demanded_birth_packets: tuple[WalshH5, ...]
    source_authenticated: bool = False

    def __post_init__(self) -> None:
        if not self.result.source_annihilated or self.result.steps != 4:
            raise ValueError("four-birth affine action did not annihilate old jet")
        if self.result.offset != self.endpoint_birth_jet:
            raise ValueError("four-birth affine action disagrees with endpoint")
        if len(self.forcing_offsets) != 4 or len(self.demanded_birth_packets) != 5:
            raise ValueError("four-birth proof is missing a required source")
        if self.source_authenticated:
            raise ValueError("source authentication belongs to an independent proof")


def compose_four_exact_birth_observations(
    actions: tuple[WideSignedCarryAction, ...],
) -> FourBirthPrimaryObservation:
    """Compose four chronological mod-16 tangents using five *real* fold rows.

    This operation consumes authenticated-in-their-own-right signed carry rows
    and verifies the affine algebra.  It is intentionally incapable of
    deciding whether those rows are the correct power-sequence sources.
    """
    if type(actions) is not tuple or len(actions) != 5:
        raise ValueError("five exact consecutive signed-fold sources are required")
    if any(type(action) is not WideSignedCarryAction for action in actions):
        raise TypeError("every source must be an exact signed-fold action")
    sign = actions[0].sign
    width = actions[0].width
    if any(action.sign != sign or action.width != width for action in actions):
        raise ValueError("source sign/width mismatch")
    birth_jets: list[tuple[int, ...]] = []
    base_jets: list[tuple[int, ...]] = []
    harmonics: list[WalshH5] = []
    for action in actions:
        # Computing a full degree-two primary jet by walking the coefficient
        # SLP is source-output work, not a claimed constant-time prime query.
        # Explicitly cap the proof cone to independently checked small widths.
        if width > 64:
            raise ValueError("five-fold full-primary observation exceeds 64 cells")
        window = demand_signed_birth_window(action, length=width)
        birth_jets.append(
            primary_jet_from_digits(window.births, degree=2, modulus=16).jet
        )
        base_jets.append(
            primary_jet_from_digits(window.digits, degree=2, modulus=16).jet
        )
        harmonics.append(window.h5)
    tangents: list[PrimaryJetAffineMorphism] = []
    forcing: list[tuple[int, int]] = []
    for i in range(4):
        twice_base = (2 * base_jets[i][0] % 16, 2 * base_jets[i][1] % 16)
        product = (
            twice_base[0] * birth_jets[i][0] % 16,
            (twice_base[0] * birth_jets[i][1] + twice_base[1] * birth_jets[i][0]) % 16,
        )
        offset = (
            (birth_jets[i + 1][0] - product[0]) % 16,
            (birth_jets[i + 1][1] - product[1]) % 16,
        )
        forcing.append(offset)
        tangents.append(
            PrimaryJetAffineMorphism.square_tangent(
                base_jets[i], offset, degree=2, modulus=16
            )
        )
    result = compose_last_four_source_tangents(tuple(tangents))
    endpoint = birth_jets[-1]
    if len(endpoint) != 2:
        raise ArithmeticError("degree-two birth jet has the wrong dimension")
    endpoint_birth_jet = (endpoint[0], endpoint[1])
    return FourBirthPrimaryObservation(
        result, endpoint_birth_jet, tuple(forcing), tuple(harmonics)
    )
