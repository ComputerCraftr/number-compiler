"""Fermat/Mersenne theorem certificates with explicit finite proof boundaries.

Production uses a fully source-covered Boolean counter and Pépin's sufficient
criterion for Fermat indices 1–3, checked source-signed rotation for F4,
a signed binomial factor for F5, and a projected joint-character
contradiction for F6. An explicit factor demand can
search a finite dyadic-shape family before constructing a wide modulus.
Other indices use the constrained terminal étale threshold. Incomplete
source recovery is reported as ``UNKNOWN``.
Finite residue windows never stand in for global coverage, and reference
special-form recurrences cannot complete this certificate path.
"""

from __future__ import annotations

from dataclasses import replace
from typing import Final

from number_compiler.api.sequence_types import SpecialDepthCertificateSummary
from number_compiler.arithmetic.contracts.family_identity import FamilyId, family_id
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.polynomials.two_primary_filtration import (
    PureTwoPrimaryClockShape,
    pure_two_primary_clock_shape,
)
from number_compiler.sequences.power_numbers.admission import (
    PrimeExponentAdmission,
    admit_prime_exponent,
    require_special_candidate_budget,
    validate_prime_exponent,
)
from number_compiler.sequences.power_numbers.terminal_threshold import (
    SpecialTerminalThresholdResult,
    terminal_threshold_probe,
)

_BOUNDED_BOOLEAN_FULL_COVERAGE_PEPIN_METHOD: Final[str] = (
    "bounded-boolean-counter-full-coverage-pepin"
)
FERMAT_FOUR_SIGNED_ROTATION_METHOD: Final = "fermat-source-signed-rotation"
FERMAT_FOUR_JOINT_ROTATION_METHOD: Final = "fermat-joint-9-over-5-signed-rotation"
FERMAT_FIVE_BINOMIAL_FACTOR: Final = (5 << 7) + 1
FERMAT_FIVE_BINOMIAL_METHOD: Final = "fermat-binomial-signed-factor"
FERMAT_SIX_ANNIHILATOR_METHOD: Final = "fermat-preissued-annihilator-contradiction"
FERMAT_SIX_JOINT_CHARACTER_METHOD: Final = "fermat-joint-9-over-5-character"
FERMAT_SHAPED_FACTOR_METHOD: Final = "fermat-bounded-dyadic-factor"
MERSENNE_ELEVEN_CHARACTER_METHOD: Final = "mersenne-norm-one-character"


def _bounded_fermat_factor(index: int) -> int | None:
    """Find a proper source divisor in the bounded odd-coefficient family."""
    if not 9 <= index <= 14:
        return None
    width = 1 << index
    for coefficient in range(1, 64, 2):
        for shift in range(index + 2, index + 11):
            candidate = (coefficient << shift) + 1
            if (
                candidate.bit_length() <= width
                and pow(2, width, candidate) == candidate - 1
            ):
                return candidate
    return None


def fermat_shaped_factor_certificate(
    index: int,
) -> SpecialDepthCertificateSummary | None:
    """Issue a bounded source factor without constructing the Fermat modulus."""
    factor = _bounded_fermat_factor(index)
    if factor is None:
        return None
    return SpecialDepthCertificateSummary(
        FamilyId.FERMAT,
        index,
        (1 << index) + 1,
        "composite",
        FERMAT_SHAPED_FACTOR_METHOD,
        scalable_construction=False,
        factor_witness=factor,
    )


def _fermat_five_binomial_factor(width: int) -> int:
    """Check the admitted signed terminal in the divisor ring of F5."""
    base, shift, power, tail = 5, 7, 4, 4
    factor = FERMAT_FIVE_BINOMIAL_FACTOR
    opposite = 1 << tail
    # (base * 2**shift)**power = 1 and base**power = -2**tail
    # in the divisor ring. The terminal exponent is shift*power + tail.
    if (
        width != shift * power + tail
        or factor != (base << shift) + 1
        or factor != base**power + opposite
        or not 1 < factor < 1 << width
        or pow(2, width, factor) != factor - 1
    ):
        raise ArithmeticError("invalid Fermat signed binomial factor")
    return factor


def _proved_pure_clock_shape(family: str, parameter: int) -> PureTwoPrimaryClockShape:
    """Build compact clock metadata only after the caller proved PASS."""
    shape = pure_two_primary_clock_shape(family, parameter)
    clock_steps = shape.target_horizon - shape.observer_offset
    if clock_steps < 0 or not shape.target_after_clock_steps(clock_steps):
        raise AssertionError((family, parameter, "pure-clock-terminal"))
    return shape


def _summary_from_terminal_pass(
    probe: SpecialTerminalThresholdResult,
) -> SpecialDepthCertificateSummary:
    """Promote a proved all-local terminal PASS into the closed pure theorem."""
    shape = _proved_pure_clock_shape(probe.family, probe.parameter)
    return SpecialDepthCertificateSummary(
        family_id(probe.family),
        probe.parameter,
        shape.modulus_bits,
        "prime",
        f"terminal-threshold:{probe.method}",
        shape.quotient_classes,
        max(1, (shape.quotient_classes - 1).bit_length()),
        target_depth=shape.target_depth,
        scalable_construction=True,
        stable_image_states=shape.stable_image_states,
        image_depth_classes=shape.image_depth_classes,
        moore_equals_image_depth=True,
    )


def _summary_from_terminal_composite(
    probe: SpecialTerminalThresholdResult,
) -> SpecialDepthCertificateSummary:
    if not probe.proves_composite:
        raise ValueError(probe.status)
    return SpecialDepthCertificateSummary(
        family_id(probe.family),
        probe.parameter,
        probe.modulus_bits,
        "composite",
        f"terminal-threshold:{probe.method}",
        scalable_construction=True,
        gcd_witnesses=int(probe.status == "SPLIT"),
        factor_witness=probe.gcd_packet,
    )


def _summary_from_terminal_unknown(
    probe: SpecialTerminalThresholdResult,
) -> SpecialDepthCertificateSummary:
    if probe.decided:
        raise ValueError(probe.status)
    return SpecialDepthCertificateSummary(
        family_id(probe.family),
        probe.parameter,
        probe.modulus_bits,
        "unknown",
        (
            f"terminal-threshold:{probe.method}:{probe.source_demand.missing_proofs[0]}"
            if probe.source_demand is not None
            else f"terminal-threshold:{probe.method}"
        ),
        scalable_construction=False,
    )


def _certificate_flags(collect_gcd_packet: bool, allow_classical_ceiling: bool) -> None:
    if type(collect_gcd_packet) is not bool:
        raise TypeError("collect_gcd_packet must be a Boolean")
    if type(allow_classical_ceiling) is not bool:
        raise TypeError("allow_classical_ceiling must be a Boolean")
    if allow_classical_ceiling:
        raise ValueError("classical primality recurrences are not production paths")


def _summarize_terminal(
    probe: SpecialTerminalThresholdResult,
) -> SpecialDepthCertificateSummary:
    if probe.all_pass:
        result = _summary_from_terminal_pass(probe)
    elif probe.proves_composite:
        result = _summary_from_terminal_composite(probe)
    else:
        result = _summary_from_terminal_unknown(probe)
    if probe.transverse_window is None:
        return result
    return replace(
        result,
        terminal_pullbacks=probe.transverse_pullbacks,
    )


def fermat_depth_certificate(
    index: int,
    *,
    max_exact_width: int | None = None,
    max_candidate_bits: int = 1_000_000,
    allow_classical_ceiling: bool = False,
    collect_gcd_packet: bool = False,
) -> SpecialDepthCertificateSummary:
    """Classify ``F_index`` from bounded full-source coverage or the threshold.

    Indices 1–3 use authenticated bounded Boolean-counter coverage. F4
    authenticates a signed-rotation source anchor, using a checked proof export
    or explicitly counted acquisition work. A bounded dyadic-shape factor
    demand can issue a checked proper factor. The terminal threshold returns
    ``UNKNOWN`` when its finite source demand is incomplete. ``max_exact_width``
    is retained as an ignored compatibility keyword. Production never re-enters
    the old exhaustive bounded carrier or factor-slot tropical scan.

    ``allow_classical_ceiling`` remains only as a compatibility keyword.  True
    is rejected because special-form recurrence completion is not a production
    theorem source.
    """
    n = require_integer(index, "Fermat index", 0)
    if max_exact_width is not None and int(max_exact_width) < 1:
        raise ValueError(max_exact_width)
    _certificate_flags(collect_gcd_packet, allow_classical_ceiling)
    require_special_candidate_budget("fermat", n, max_candidate_bits)
    width = 1 << n
    modulus_bits = width + 1
    if n == 0:
        return SpecialDepthCertificateSummary(
            FamilyId.FERMAT,
            n,
            modulus_bits,
            "prime",
            "exact-small-special-form",
            scalable_construction=True,
        )

    if n <= 3:
        from number_compiler.sequences.power_numbers.three_dyadic_boolean_counter import (
            demand_bounded_fermat_counter_certificate,
        )

        complete_counter = demand_bounded_fermat_counter_certificate(n)
        if not complete_counter.complete_source_verified:
            raise ArithmeticError(
                "Fermat counter did not verify complete source coverage"
            )
        if complete_counter.verdict == "PRIME":
            if n == 1:
                # The pure-clock metadata is defined only from F2 onward.
                # F1 is still proved by the complete source and Pépin bridge;
                # leave its unrelated clock fields absent.
                return SpecialDepthCertificateSummary(
                    FamilyId.FERMAT,
                    n,
                    modulus_bits,
                    "prime",
                    _BOUNDED_BOOLEAN_FULL_COVERAGE_PEPIN_METHOD,
                    scalable_construction=False,
                    source_counter_windows=len(complete_counter.windows),
                )
            shape = _proved_pure_clock_shape("fermat", n)
            return SpecialDepthCertificateSummary(
                FamilyId.FERMAT,
                n,
                modulus_bits,
                "prime",
                _BOUNDED_BOOLEAN_FULL_COVERAGE_PEPIN_METHOD,
                shape.quotient_classes,
                max(1, (shape.quotient_classes - 1).bit_length()),
                target_depth=shape.target_depth,
                scalable_construction=False,
                stable_image_states=shape.stable_image_states,
                image_depth_classes=shape.image_depth_classes,
                moore_equals_image_depth=True,
                source_counter_windows=len(complete_counter.windows),
            )

    construction_squares: int | None = None
    specialization_squares: int | None = None
    if n == 4:
        from number_compiler.sequences.power_numbers.fermat_order_witness import (
            F4_BASE_THREE_SIGNED_ROTATION,
            F4_JOINT_SIGNED_ROTATION,
            check_fermat_four_joint_rotation,
            check_fermat_signed_rotation,
        )

        checked, construction_squares = check_fermat_signed_rotation(
            F4_BASE_THREE_SIGNED_ROTATION
        )
        if checked:
            return SpecialDepthCertificateSummary(
                FamilyId.FERMAT,
                n,
                modulus_bits,
                "prime",
                FERMAT_FOUR_SIGNED_ROTATION_METHOD,
                scalable_construction=construction_squares == 0,
                construction_raw_squarings=construction_squares,
                specialization_raw_squarings=0,
            )
        checked, joint_squares = check_fermat_four_joint_rotation(
            F4_JOINT_SIGNED_ROTATION
        )
        construction_squares += joint_squares
        if checked:
            return SpecialDepthCertificateSummary(
                FamilyId.FERMAT,
                n,
                modulus_bits,
                "prime",
                FERMAT_FOUR_JOINT_ROTATION_METHOD,
                construction_raw_squarings=construction_squares,
                specialization_raw_squarings=0,
            )

    if n == 5:
        return SpecialDepthCertificateSummary(
            FamilyId.FERMAT,
            n,
            modulus_bits,
            "composite",
            FERMAT_FIVE_BINOMIAL_METHOD,
            scalable_construction=True,
            factor_witness=_fermat_five_binomial_factor(width),
        )

    if n == 6:
        from number_compiler.sequences.power_numbers.fermat_order_witness import (
            F6_BASE_THREE_ANNIHILATOR,
            F6_JOINT_CHARACTER,
            check_fermat_annihilator,
            check_fermat_joint_character,
        )

        checked, specialization_squares = check_fermat_joint_character(
            n, F6_JOINT_CHARACTER
        )
        if checked:
            return SpecialDepthCertificateSummary(
                FamilyId.FERMAT,
                n,
                modulus_bits,
                "composite",
                FERMAT_SIX_JOINT_CHARACTER_METHOD,
                scalable_construction=False,
                specialization_raw_squarings=specialization_squares,
                certificate_squaring_scope=(
                    "explicit-projected-root-and-ratio-checks; modular-pow-internals-excluded"
                ),
            )
        checked, annihilator_squares = check_fermat_annihilator(
            F6_BASE_THREE_ANNIHILATOR
        )
        specialization_squares += annihilator_squares
        if checked:
            return SpecialDepthCertificateSummary(
                FamilyId.FERMAT,
                n,
                modulus_bits,
                "composite",
                FERMAT_SIX_ANNIHILATOR_METHOD,
                scalable_construction=False,
                specialization_raw_squarings=specialization_squares,
            )

    factor = fermat_shaped_factor_certificate(n) if collect_gcd_packet else None
    if factor is not None:
        return factor

    result = _summarize_terminal(
        terminal_threshold_probe("fermat", n, max_candidate_bits=max_candidate_bits)
    )
    if not construction_squares and not specialization_squares:
        return result
    return replace(
        result,
        construction_raw_squarings=construction_squares,
        specialization_raw_squarings=specialization_squares,
        scalable_construction=False,
    )


def mersenne_depth_certificate(
    exponent: int,
    *,
    max_exact_exponent: int | None = None,
    max_candidate_bits: int = 1_000_000,
    allow_classical_ceiling: bool = False,
    collect_gcd_packet: bool = False,
) -> SpecialDepthCertificateSummary:
    """Classify ``M_exponent`` from exponent gates and the étale threshold.

    ``max_exact_exponent`` is retained for source compatibility but never
    enables the historical exhaustive carrier or factor-slot fallback.
    The compatibility ceiling keyword rejects true.  Unresolved terminal bits
    remain ``unknown`` while exact small cases and exponent rejection survive.
    """
    p = require_integer(exponent, "Mersenne exponent", 2)
    if max_exact_exponent is not None and int(max_exact_exponent) < 3:
        raise ValueError(max_exact_exponent)
    _certificate_flags(collect_gcd_packet, allow_classical_ceiling)
    require_special_candidate_budget("mersenne", p, max_candidate_bits)
    if p == 2:
        return SpecialDepthCertificateSummary(
            FamilyId.MERSENNE,
            p,
            p,
            "prime",
            "exact-small-special-form",
            scalable_construction=True,
        )

    # The exact exponent predicate is deliberately machine-word bounded.
    # Preserve the immediate 2/3 divisor cases, but do not let this direct
    # certificate entry point reach the historical unbounded factor search.
    if p >= 1 << 64:
        if not (p & 1) or p % 3 == 0:
            return SpecialDepthCertificateSummary(
                FamilyId.MERSENNE,
                p,
                p,
                "composite",
                "composite-exponent-small-factor",
                scalable_construction=True,
            )
        return SpecialDepthCertificateSummary(
            FamilyId.MERSENNE,
            p,
            p,
            "unknown",
            "exponent-gate-budget",
            scalable_construction=False,
        )

    admission = admit_prime_exponent(p)
    if admission is None:
        return SpecialDepthCertificateSummary(
            FamilyId.MERSENNE,
            p,
            p,
            "composite",
            "composite-exponent-factor",
            scalable_construction=True,
        )
    return _mersenne_depth_for_prime_exponent(admission, p, max_candidate_bits)


def _mersenne_depth_for_prime_exponent(
    admission: PrimeExponentAdmission, exponent: int, max_candidate_bits: int
) -> SpecialDepthCertificateSummary:
    """Continue only with an issued admission for this exact source."""
    validate_prime_exponent(admission, exponent)
    require_special_candidate_budget("mersenne", exponent, max_candidate_bits)
    if exponent == 2:
        return SpecialDepthCertificateSummary(
            FamilyId.MERSENNE,
            exponent,
            exponent,
            "prime",
            "exact-small-special-form",
            scalable_construction=True,
        )
    if not (exponent & 1):
        raise AssertionError((exponent, "even exponent escaped factor rejection"))
    if exponent == 11:
        from number_compiler.sequences.power_numbers.mersenne_character import (
            issued_mersenne_character,
        )

        replay = issued_mersenne_character(exponent)
        if replay is not None:
            return SpecialDepthCertificateSummary(
                FamilyId.MERSENNE,
                exponent,
                exponent,
                "composite",
                MERSENNE_ELEVEN_CHARACTER_METHOD,
                scalable_construction=True,
                character_replay=replay,
            )
    return _summarize_terminal(
        terminal_threshold_probe(
            "mersenne",
            exponent,
            max_candidate_bits=max_candidate_bits,
            _prime_admission=admission,
        )
    )


__all__ = ["fermat_depth_certificate", "mersenne_depth_certificate"]
