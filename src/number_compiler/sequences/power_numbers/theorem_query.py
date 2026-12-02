"""Demand-driven theorem resolution for Fermat and Mersenne sources.

Raw special-number compilation knows the source digits exactly and therefore
must never pay for primality classification.  This module owns theorem work
behind an explicit query boundary.  Small-factor projection is opt-in; the
exact path uses the compact constrained étale germ.  An unresolved recovery
stays guarded rather than being completed by a special-form recurrence.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.program_word import from_runs
from number_compiler.arithmetic.contracts.family_identity import FamilyId, family_id
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.projection.output_quotient import SpecialSourceGuard
from number_compiler.sequences.power_numbers.admission import (
    require_special_candidate_budget,
)
from number_compiler.sequences.power_numbers.numbers import (
    FermatNumberSpec,
    MersenneNumberSpec,
)

if TYPE_CHECKING:
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
    from number_compiler.api.sequence_types import (
        FactoredRadixProjection,
        SpecialDepthCertificateSummary,
    )
    from number_compiler.sequences.power_numbers.admission import (
        _PrimeExponent,
    )
    from number_compiler.sequences.power_numbers.factored_quotient import (
        FactoredQuotient,
    )
    from number_compiler.sequences.power_numbers.germ import SpecialGermConstraintState


@dataclass(frozen=True, slots=True)
class SpecialTheoremResolution:
    """Source-theorem evidence and the work that originally produced it.

    A cached resolution retains those measurements. Reading it again does not
    perform the certificate squarings or the recorded factor probe.
    """

    family: str
    parameter: int
    source_guard: SpecialSourceGuard
    primality: SpecialDepthCertificateSummary | None = None
    projection_method: str = "deferred"
    factor_witness: int | None = None
    composite_exponent_factor: MersenneNumberSpec | None = None
    factored_projection: FactoredRadixProjection | None = None
    etale_ring_multiplications: int | None = None
    factor_query_status: str = "not-requested"
    quotient_factor: FactoredQuotient | None = None

    @property
    def decided(self) -> bool:
        return self.source_guard.resolved


def validate_cached_theorem(
    result: SpecialTheoremResolution, family: str, parameter: int
) -> None:
    """Check the candidate and retained quotient before reusing a receipt."""
    if (
        type(result) is not SpecialTheoremResolution
        or result.family != family
        or result.parameter != parameter
        or result.source_guard.family != family
        or result.source_guard.parameter != parameter
    ):
        raise ValueError("cached theorem has another source")
    quotient = result.quotient_factor
    if quotient is not None:
        quotient.validate()
        if (
            quotient.family != family
            or quotient.parameter != parameter
            or result.factor_witness != quotient.factor
            or result.source_guard.failure_bit is not True
        ):
            raise ValueError("cached quotient has another theorem source")
    elif result.projection_method == "factored_digit_witness":
        factor = result.factor_witness
        if type(factor) is not int or factor <= 1:
            raise ValueError("cached projected factor has another theorem source")
        if family == "fermat":
            exponent = 1 << parameter
            proper = factor.bit_length() < exponent + 1
            divides = pow(2, exponent, factor) == factor - 1
        else:
            proper = factor.bit_length() < parameter
            divides = pow(2, parameter, factor) == 1
        if not proper or not divides or result.source_guard.failure_bit is not True:
            raise ValueError("cached projected factor has another theorem source")
    certificate = result.primality
    if certificate is not None and (
        certificate.family.value != family
        or certificate.parameter != parameter
        or (
            certificate.status == "prime"
            and result.source_guard.failure_bit is not False
        )
        or (
            certificate.status == "composite"
            and result.source_guard.failure_bit is not True
        )
    ):
        raise ValueError("cached certificate has another theorem source")


def constrained_theorem_result(
    family: str,
    parameter: int,
    state: SpecialGermConstraintState,
    cached: SpecialTheoremResolution | None,
) -> SpecialTheoremResolution:
    """Preserve checked evidence when its own constraint bit is read back."""
    failure = state.constraint_failure_bit
    if failure is None:
        raise ValueError("special theorem constraint is unresolved")
    support, modulus = state.support_gcd, state.support_modulus
    if (
        support is None
        and cached is not None
        and cached.source_guard.family == family
        and cached.source_guard.parameter == parameter
        and cached.source_guard.failure_bit is failure
    ):
        return cached
    method = (
        "pulled-back-support-defect" if support is not None else "checked-theorem-mask"
    )
    return SpecialTheoremResolution(
        family,
        parameter,
        SpecialSourceGuard(family, parameter, failure, method),
        projection_method=method,
        factor_witness=support
        if support is not None and modulus is not None and 1 < support < modulus
        else None,
    )


def fermat_terminal(
    result: SpecialTheoremResolution,
    source: tuple[str, int],
    constraint: SpecialGermConstraintState | None,
    include_factor: bool,
) -> SpecialTheoremResolution | None:
    """Transport an admitted F4 or F5 terminal proof through the query cache."""
    family, parameter = source
    certificate = result.primality
    if family != "fermat" or parameter not in (4, 5):
        return None
    if certificate is None:
        if parameter == 4 and (
            result.source_guard.method == "fermat-source-signed-rotation"
            or result.projection_method == "fermat-source-signed-rotation"
        ):
            raise ValueError("invalid cached Fermat signed-rotation certificate")
        return None
    if parameter == 4:
        from number_compiler.api.sequence_types import SpecialDepthCertificateSummary
        from number_compiler.sequences.power_numbers.certificate import (
            FERMAT_FOUR_SIGNED_ROTATION_METHOD,
        )

        guard = result.source_guard
        if (
            type(certificate) is SpecialDepthCertificateSummary
            and certificate.method != FERMAT_FOUR_SIGNED_ROTATION_METHOD
            and guard.method != FERMAT_FOUR_SIGNED_ROTATION_METHOD
            and result.projection_method != FERMAT_FOUR_SIGNED_ROTATION_METHOD
        ):
            return None
        expected_failure = (
            None if constraint is None else constraint.constraint_failure_bit
        )
        if expected_failure is not None and guard.failure_bit is not expected_failure:
            raise ValueError("cached Fermat terminal contradicts refined source mask")
        if (
            type(certificate) is not SpecialDepthCertificateSummary
            or result.family != family
            or result.parameter != parameter
            or certificate.family is not FamilyId.FERMAT
            or certificate.parameter != parameter
            or certificate.modulus_bits != 17
            or certificate.status != "prime"
            or certificate.method != FERMAT_FOUR_SIGNED_ROTATION_METHOD
            or type(certificate.construction_raw_squarings) is not int
            or certificate.construction_raw_squarings not in (0, 11)
            or type(certificate.specialization_raw_squarings) is not int
            or certificate.specialization_raw_squarings != 0
            or type(certificate.scalable_construction) is not bool
            or certificate.scalable_construction
            != (certificate.construction_raw_squarings == 0)
            or certificate
            != SpecialDepthCertificateSummary(
                FamilyId.FERMAT,
                4,
                17,
                "prime",
                FERMAT_FOUR_SIGNED_ROTATION_METHOD,
                construction_raw_squarings=certificate.construction_raw_squarings,
                specialization_raw_squarings=0,
                scalable_construction=certificate.scalable_construction,
            )
            or certificate.factor_witness is not None
            or result.factor_witness is not None
            or result.etale_ring_multiplications is not None
            or result.factor_query_status not in ("not-requested", "not-applicable")
            or guard.family != family
            or guard.parameter != parameter
            or guard.failure_bit is not False
            or guard.method != certificate.method
            or result.projection_method != certificate.method
        ):
            raise ValueError("invalid cached Fermat signed-rotation certificate")
        status = "not-applicable" if include_factor else "not-requested"
        return (
            result
            if result.factor_query_status == status
            else replace(result, factor_query_status=status)
        )
    from number_compiler.sequences.power_numbers.certificate import (
        FERMAT_FIVE_BINOMIAL_FACTOR,
        FERMAT_FIVE_BINOMIAL_METHOD,
    )

    factor = certificate.factor_witness
    guard = result.source_guard
    if (
        type(factor) is not int
        or factor != FERMAT_FIVE_BINOMIAL_FACTOR
        or result.factor_witness != factor
        or result.family != family
        or result.parameter != parameter
        or result.etale_ring_multiplications is not None
        or certificate.parameter != parameter
        or certificate.family.value != family
        or certificate.modulus_bits != (1 << parameter) + 1
        or certificate.status != "composite"
        or certificate.method != FERMAT_FIVE_BINOMIAL_METHOD
        or guard.family != family
        or guard.parameter != parameter
        or guard.failure_bit is not True
        or guard.method != certificate.method
        or result.projection_method != certificate.method
    ):
        raise ValueError("invalid cached Fermat terminal factor")
    status = "available" if include_factor else "not-requested"
    if result.factor_query_status == status:
        return result
    return replace(result, factor_query_status=status)


def _factored_projection(
    family: str,
    parameter: int,
    factor_limit: int,
) -> FactoredRadixProjection | None:
    factor_limit = int(factor_limit)
    if factor_limit < 2:
        return None
    from number_compiler.api.sequence_terms import factored_word_projection
    from number_compiler.sequences.prime.congruence import (
        FactoredPrimeAutomaton,
    )

    automaton = FactoredPrimeAutomaton.build(factor_limit)
    if family == "fermat":
        number = FermatNumberSpec(parameter)
        word = (
            from_runs(((1, 2),))
            if parameter == 0
            else from_runs(((1, 1), (0, number.exponent - 1), (1, 1)))
        )
    else:
        word = from_runs(((1, parameter),))
    return factored_word_projection(word, 2, automaton)


def _apply_projected_factor(
    result: SpecialTheoremResolution, factor_limit: int
) -> SpecialTheoremResolution:
    """Retain a newly requested proper divisor even when a mask is cached."""
    projection = result.factored_projection
    if projection is None or projection.small_factor_witness is None:
        return result
    width = (
        FermatNumberSpec(result.parameter).bit_length_extent
        if result.family == "fermat"
        else MersenneNumberSpec(result.parameter).bit_length
    )
    if width <= max(1, factor_limit.bit_length()):
        return result
    if result.source_guard.failure_bit is False:
        raise ValueError("projected factor contradicts the checked source")
    if result.factor_witness is not None:
        return result
    if result.primality is not None or result.quotient_factor is not None:
        return replace(result, factor_witness=int(projection.small_factor_witness))
    return replace(
        result,
        source_guard=SpecialSourceGuard(
            result.family, result.parameter, True, "factored_digit_witness"
        ),
        projection_method="factored_digit_witness",
        factor_witness=int(projection.small_factor_witness),
    )


def _registered_quotient_factor(
    family: str,
    parameter: int,
    *,
    include_factor: bool,
    max_candidate_bits: int,
    max_factor_products: int,
) -> SpecialTheoremResolution | None:
    # Preserve already established small-source authorities before trying the
    # same bounded source grammar on the remaining candidate domain.
    if (family == "fermat" and parameter <= 6) or (
        family == "mersenne" and parameter <= 13
    ):
        return None
    from number_compiler.api.sequence_types import SpecialDepthCertificateSummary
    from number_compiler.sequences.power_numbers.factored_quotient import (
        fermat_factored_quotient,
        mersenne_factored_quotient,
    )

    resolve = (
        fermat_factored_quotient if family == "fermat" else mersenne_factored_quotient
    )
    evidence = resolve(
        parameter,
        max_candidate_bits=max_candidate_bits,
        **({"max_products": max_factor_products} if include_factor else {}),
    )
    if evidence is None:
        return None
    evidence.validate()
    if evidence.family != family or evidence.parameter != parameter:
        raise ArithmeticError("factored quotient returned evidence for another source")
    method = f"{family}-factored-quotient"
    certificate = SpecialDepthCertificateSummary(
        family_id(family),
        parameter,
        (1 << parameter) + 1 if family == "fermat" else parameter,
        "composite",
        method,
        factor_witness=evidence.factor,
    )
    return SpecialTheoremResolution(
        family,
        parameter,
        SpecialSourceGuard.from_certificate_status(
            family, parameter, "composite", method
        ),
        primality=certificate,
        projection_method=method,
        factor_witness=evidence.factor,
        factor_query_status="available" if include_factor else "not-requested",
        quotient_factor=evidence,
    )


def resolve_special_theorem(
    family: str,
    parameter: int,
    *,
    factor_limit: int = 1000,
    use_factor_projection: bool = False,
    use_terminal_certificate: bool = True,
    allow_classical_ceiling: bool = False,
    collect_etale_factor: bool = False,
    max_factor_products: int = 4096,
    max_candidate_bits: int = 1_000_000,
) -> SpecialTheoremResolution:
    """Resolve only when a theorem-sensitive consumer explicitly asks.

    The ordering is cheap exponent rejection first, optional explicitly
    requested small-factor projection, then compact pulled-back germ
    constraints.  An unresolved compact probe returns a guarded ``unknown``.
    ``allow_classical_ceiling`` is a rejected compatibility keyword; reference
    recurrences cannot decide a production theorem query.
    """
    if type(collect_etale_factor) is not bool:
        raise TypeError("collect_etale_factor must be a Boolean")
    if type(max_factor_products) is not int or max_factor_products < 0:
        raise ValueError("max_factor_products must be a nonnegative integer")
    family = str(family)
    parameter = int(parameter)
    if family not in ("fermat", "mersenne"):
        raise ValueError(family)
    if parameter < 0 or (family == "mersenne" and parameter < 2):
        raise ValueError(parameter)
    if type(allow_classical_ceiling) is not bool:
        raise TypeError("allow_classical_ceiling must be a Boolean")
    if allow_classical_ceiling:
        raise ValueError("classical primality recurrences are not production paths")
    require_special_candidate_budget(family, parameter, max_candidate_bits)

    if (
        family == "mersenne"
        and parameter >= 1 << 64
        and parameter % 2
        and parameter % 3
    ):
        return SpecialTheoremResolution(
            family,
            parameter,
            SpecialSourceGuard(family, parameter, None, "exponent-gate-budget"),
            projection_method="exponent-gate-budget",
        )

    exponent_factor = None
    prime_admission = None
    if family == "mersenne":
        # The theorem gate needs only the prime/composite bit.  Use the exact
        # deterministic u64 predicate first; produce an actual factor only on
        # the composite branch because that witness is part of this API result.
        from number_compiler.sequences.power_numbers.admission import (
            _admit_prime_exponent,
        )
        from number_compiler.sequences.power_numbers.numbers import (
            mersenne_composite_exponent_factor,
        )

        if parameter < 1 << 64:
            prime_admission = _admit_prime_exponent(parameter)
        if prime_admission is None:
            exponent_factor = mersenne_composite_exponent_factor(
                parameter, max_divisor=1000
            )
            guard = SpecialSourceGuard(
                "mersenne",
                parameter,
                True,
                "composite_exponent_factor",
            )
            return SpecialTheoremResolution(
                family,
                parameter,
                guard,
                projection_method="exponent_factor",
                composite_exponent_factor=exponent_factor,
                factor_query_status=(
                    ("available" if exponent_factor is not None else "no-split")
                    if collect_etale_factor
                    else "not-requested"
                ),
            )

    projection = None
    witness = None
    proper_witness = None
    if use_factor_projection:
        projection = _factored_projection(family, parameter, factor_limit)
        if projection is not None:
            witness = projection.small_factor_witness
            number_bits = (
                FermatNumberSpec(parameter).bit_length_extent
                if family == "fermat"
                else MersenneNumberSpec(parameter).bit_length
            )
            # If N has more bits than the complete search limit, a witnessed
            # factor <= limit is necessarily proper.  For small N, defer to the
            # exact terminal certificate rather than labelling N itself a factor.
            if witness is not None and number_bits > max(
                1, int(factor_limit).bit_length()
            ):
                proper_witness = int(witness)
                guard = SpecialSourceGuard(
                    family,
                    parameter,
                    True,
                    "factored_digit_witness",
                )
                return SpecialTheoremResolution(
                    family,
                    parameter,
                    guard,
                    projection_method="factored_digit_witness",
                    factor_witness=proper_witness,
                    factored_projection=projection,
                )

    if not use_terminal_certificate:
        guard = SpecialSourceGuard(family, parameter, None, "deferred")
        return SpecialTheoremResolution(
            family,
            parameter,
            guard,
            projection_method="deferred",
            factor_witness=proper_witness,
            composite_exponent_factor=exponent_factor,
            factored_projection=projection,
        )

    quotient = _registered_quotient_factor(
        family,
        parameter,
        include_factor=collect_etale_factor,
        max_candidate_bits=max_candidate_bits,
        max_factor_products=max_factor_products,
    )
    if quotient is not None:
        return (
            quotient
            if projection is None
            else replace(quotient, factored_projection=projection)
        )

    from number_compiler.sequences.power_numbers.certificate import (
        _mersenne_depth_for_prime_exponent,
        fermat_depth_certificate,
    )

    if family == "fermat":
        certificate = fermat_depth_certificate(
            parameter,
            max_candidate_bits=max_candidate_bits,
            allow_classical_ceiling=allow_classical_ceiling,
            collect_gcd_packet=collect_etale_factor or 9 <= parameter <= 14,
        )
    else:
        if prime_admission is None:
            raise AssertionError("Mersenne prime admission was not issued")
        certificate = _mersenne_depth_for_prime_exponent(
            prime_admission, parameter, max_candidate_bits
        )
    guard = SpecialSourceGuard.from_certificate_status(
        family,
        parameter,
        certificate.status,
        certificate.method,
    )
    result = SpecialTheoremResolution(
        family,
        parameter,
        guard,
        primality=certificate,
        projection_method=certificate.method,
        factor_witness=certificate.factor_witness or proper_witness,
        composite_exponent_factor=exponent_factor,
        factored_projection=projection,
    )
    return (
        with_etale_factor(
            result,
            max_products=max_factor_products,
            _shape_checked=family == "fermat" and 9 <= parameter <= 14,
            _prime_admission=prime_admission,
        )
        if collect_etale_factor
        else result
    )


def with_etale_factor(
    result: SpecialTheoremResolution,
    *,
    max_products: int = 4096,
    _shape_checked: bool = False,
    _prime_admission: _PrimeExponent | None = None,
) -> SpecialTheoremResolution:
    """Demand a separate, budgeted coefficient-gcd witness.

    This never reruns a primality recurrence or scans factors.  A proper divisor
    recovered from an unresolved candidate is itself exact composite evidence;
    a zero/non-splitting probe leaves the primality status unchanged.
    """
    if type(max_products) is not int or max_products < 0:
        raise ValueError("max_products must be a nonnegative integer")
    if (
        result.source_guard.family != result.family
        or result.source_guard.parameter != result.parameter
    ):
        raise ValueError(f"foreign {result.family.capitalize()} factor source")
    if _prime_admission is not None:
        from number_compiler.sequences.power_numbers.admission import (
            _validate_prime_exponent,
        )

        if result.family != "mersenne":
            raise ValueError("Fermat source cannot use a Mersenne exponent admission")
        _validate_prime_exponent(_prime_admission, result.parameter)
    if result.factor_witness is not None:
        return replace(result, factor_query_status="available")
    if (
        result.family == "fermat"
        and not _shape_checked
        and 9 <= result.parameter <= 14
        and result.primality is not None
        and result.primality.status == "unknown"
    ):
        if (
            result.source_guard.family != result.family
            or result.source_guard.parameter != result.parameter
            or result.primality.family.value != result.family
            or result.primality.parameter != result.parameter
            or result.primality.modulus_bits != (1 << result.parameter) + 1
            or result.source_guard.failure_bit is not None
        ):
            raise ValueError("foreign Fermat factor source")
        from number_compiler.sequences.power_numbers.certificate import (
            fermat_shaped_factor_certificate,
        )

        checked = fermat_shaped_factor_certificate(result.parameter)
        if checked is not None:
            return replace(
                result,
                source_guard=SpecialSourceGuard.from_certificate_status(
                    result.family, result.parameter, checked.status, checked.method
                ),
                primality=checked,
                projection_method=checked.method,
                factor_witness=checked.factor_witness,
                factor_query_status="available",
            )
    if result.source_guard.failure_bit is False:
        return replace(result, factor_query_status="not-applicable")
    if result.composite_exponent_factor is not None:
        return replace(result, factor_query_status="available")
    if result.family == "mersenne" and _prime_admission is None:
        from number_compiler.sequences.power_numbers.numbers import (
            mersenne_composite_exponent_factor,
            mersenne_exponent_is_prime,
        )

        if result.parameter >= 1 << 64 or not mersenne_exponent_is_prime(
            result.parameter
        ):
            exponent_factor = mersenne_composite_exponent_factor(
                result.parameter, max_divisor=1000
            )
            return replace(
                result,
                composite_exponent_factor=exponent_factor,
                factor_query_status="available"
                if exponent_factor is not None
                else "no-split",
            )
    from number_compiler.sequences.power_numbers.etale_factor import (
        factor_probe_product_count,
        fermat_additive_etale_frobenius_probe,
        mersenne_additive_etale_frobenius_probe,
    )

    if result.family == "fermat" and result.parameter >= max_products.bit_length():
        return replace(result, factor_query_status="product-budget-exceeded")
    required = factor_probe_product_count(result.family, result.parameter)
    if required > max_products:
        return replace(result, factor_query_status="product-budget-exceeded")
    probe = (
        fermat_additive_etale_frobenius_probe(result.parameter)
        if result.family == "fermat"
        else mersenne_additive_etale_frobenius_probe(result.parameter)
    )
    factor = next(iter(probe.nontrivial_gcds), None)
    if factor is None:
        return replace(
            result,
            etale_ring_multiplications=probe.ring_multiplications,
            factor_query_status="no-split",
        )

    from number_compiler.api.sequence_types import SpecialDepthCertificateSummary

    method = "additive-etale-coefficient-gcd"
    certificate = SpecialDepthCertificateSummary(
        family_id(result.family),
        result.parameter,
        probe.candidate_modulus.bit_length(),
        "composite",
        method,
        scalable_construction=False,
        gcd_witnesses=1,
        factor_witness=factor,
    )
    return replace(
        result,
        source_guard=SpecialSourceGuard(
            result.family,
            result.parameter,
            True,
            method,
        ),
        primality=certificate,
        projection_method=method,
        factor_witness=factor,
        etale_ring_multiplications=probe.ring_multiplications,
        factor_query_status="available",
    )


__all__ = ["SpecialTheoremResolution", "resolve_special_theorem"]


def resolve_compiler_theorem(
    self: CanonicalSequenceCompiler,
    family: str,
    parameter: int,
    *,
    factor_limit: int = 1000,
    use_factor_projection: bool = False,
    use_terminal_certificate: bool = True,
    allow_classical_ceiling: bool = False,
    collect_etale_factor: bool = False,
    max_factor_products: int = 4096,
    max_candidate_bits: int = 1_000_000,
) -> SpecialTheoremResolution:
    """Explicitly demand Fermat/Mersenne theorem classification.

    Compilation never requests primality. Consume existing source constraints
    before new theorem work; classical recurrence completion is forbidden.
    ``collect_etale_factor`` requests a separately charged coefficient-gcd
    witness, which can establish compositeness for an unresolved candidate.
    """
    if type(family) is not str:
        raise TypeError("special family must be a string")
    parameter = require_integer(parameter, "special parameter", 0)
    factor_limit = require_integer(factor_limit, "factor limit", 0)
    max_factor_products = require_integer(max_factor_products, "factor products", 0)
    if (
        type(use_factor_projection) is not bool
        or type(use_terminal_certificate) is not bool
        or type(allow_classical_ceiling) is not bool
        or type(collect_etale_factor) is not bool
    ):
        raise TypeError("special theorem policies must be Booleans")
    if allow_classical_ceiling:
        raise ValueError("classical primality recurrences are not production paths")
    from number_compiler.sequences.power_numbers.admission import (
        require_special_candidate_budget,
    )

    require_special_candidate_budget(family, parameter, max_candidate_bits)
    from number_compiler.sequences.power_numbers.theorem_query import (
        _factored_projection,
        constrained_theorem_result,
        fermat_terminal,
        validate_cached_theorem,
        with_etale_factor,
    )
    from number_compiler.sequences.power_numbers.theorem_query import (
        resolve_special_theorem as resolve_special_theorem_query,
    )

    projection_requested = use_factor_projection and factor_limit >= 2
    factor_key = factor_limit if projection_requested else 0
    base_key = (
        family,
        parameter,
        factor_key,
        projection_requested,
        use_terminal_certificate,
    )
    base_result_key = (*base_key, False, 0)
    key = (
        *base_key,
        collect_etale_factor,
        max_factor_products if collect_etale_factor else 0,
    )
    base = self._theorem_cache.get(base_result_key)
    state = self._special_constraint_state(family, parameter)
    if base is None and projection_requested:
        canonical_key = (
            family,
            parameter,
            0,
            False,
            use_terminal_certificate,
            False,
            0,
        )
        canonical = self._theorem_cache.get(canonical_key)
        if canonical is not None:
            validate_cached_theorem(canonical, family, parameter)
            base = replace(
                canonical,
                factored_projection=_factored_projection(
                    family, parameter, factor_limit
                ),
            )
            self._theorem_cache[base_result_key] = base
    if base is not None:
        validate_cached_theorem(base, family, parameter)
    if base is not None and state.support_gcd is None and use_terminal_certificate:
        terminal = fermat_terminal(
            base, (family, parameter), state, collect_etale_factor
        )
        if terminal is not None:
            return terminal
    factor_witness_key = (
        "etale-factor-witness",
        family,
        parameter,
        use_terminal_certificate,
    )
    factor_cache_key = (
        "etale-factor-output",
        max_factor_products,
        family,
        parameter,
        projection_requested,
        factor_key,
        use_terminal_certificate,
    )
    cached_factor = None
    known_witness = None
    if collect_etale_factor:
        # Factor output enriches the existing theorem result without replaying it.
        known_witness = self._theorem_cache.get(factor_witness_key)
        cached_factor = self._theorem_cache.get(factor_cache_key)
        if cached_factor is not None:
            validate_cached_theorem(cached_factor, family, parameter)
    pulled_bit = state.constraint_failure_bit
    if (
        collect_etale_factor
        and cached_factor is not None
        and (
            cached_factor.factor_witness is not None
            or known_witness is None
            or known_witness.factor_witness is None
        )
    ):
        support = state.support_gcd
        modulus = state.support_modulus
        if support is None or modulus is None or not 1 < support < modulus:
            return cached_factor
        if cached_factor.factor_witness == support:
            return cached_factor
    if collect_etale_factor:
        support = state.support_gcd
        modulus = state.support_modulus
        support_is_proper = (
            support is not None and modulus is not None and 1 < support < modulus
        )
        if (
            known_witness is not None
            and known_witness.factor_witness is not None
            and (not support_is_proper or known_witness.factor_witness == support)
        ):
            validate_cached_theorem(known_witness, family, parameter)
            if (
                state.constraint_failure_bit is not None
                and known_witness.source_guard.failure_bit
                is not state.constraint_failure_bit
            ):
                raise ValueError("cached factor contradicts the source constraint")
            projection = (
                _factored_projection(family, parameter, factor_limit)
                if projection_requested
                else None
            )
            result = (
                known_witness
                if projection is None and known_witness.factored_projection is None
                else replace(known_witness, factored_projection=projection)
            )
            self._theorem_cache[factor_cache_key] = result
            return result
    if pulled_bit is not None:
        result = constrained_theorem_result(family, parameter, state, base)
        if projection_requested and result.factored_projection is None:
            result = replace(
                result,
                factored_projection=_factored_projection(
                    family, parameter, factor_limit
                ),
            )
        if projection_requested:
            result = _apply_projected_factor(result, factor_limit)
        if collect_etale_factor:
            result = with_etale_factor(result, max_products=max_factor_products)
            self._theorem_cache[factor_cache_key] = result
            if result.factor_witness is not None:
                self._theorem_cache[factor_witness_key] = result
        return result
    old = self._theorem_cache.get(key)
    if old is not None:
        validate_cached_theorem(old, family, parameter)
        return old
    # Enrich the admitted base result, charging only new witness work.
    if collect_etale_factor and base is not None:
        out = with_etale_factor(base, max_products=max_factor_products)
    else:
        out = resolve_special_theorem_query(
            family,
            parameter,
            factor_limit=factor_limit,
            use_factor_projection=use_factor_projection,
            use_terminal_certificate=use_terminal_certificate,
            allow_classical_ceiling=allow_classical_ceiling,
            collect_etale_factor=collect_etale_factor,
            max_factor_products=max_factor_products,
            max_candidate_bits=max_candidate_bits,
        )
    if out.source_guard.failure_bit is not None:
        from number_compiler.projection.output_quotient import SpecialBranchMask

        theorem_mask = SpecialBranchMask(0b10 if out.source_guard.failure_bit else 0b01)
        self._refine_special_constraint_mask(family, parameter, theorem_mask)
    if projection_requested and (
        out.primality is not None
        or out.quotient_factor is not None
        or out.factor_witness is not None
    ):
        canonical_key = (
            family,
            parameter,
            0,
            False,
            use_terminal_certificate,
            False,
            0,
        )
        if canonical_key not in self._theorem_cache:
            self._theorem_cache[canonical_key] = replace(
                out, factored_projection=None, factor_query_status="not-requested"
            )
    if collect_etale_factor:
        terminal = (
            fermat_terminal(out, (family, parameter), None, False)
            if use_terminal_certificate
            else None
        )
        if terminal is not None:
            self._theorem_cache[base_result_key] = terminal
        else:
            if out.quotient_factor is not None:
                self._theorem_cache[base_result_key] = replace(
                    out, factor_query_status="not-requested"
                )
            self._theorem_cache[factor_cache_key] = out
            if out.factor_witness is not None:
                self._theorem_cache[factor_witness_key] = out
    self._theorem_cache[key] = out
    return out
