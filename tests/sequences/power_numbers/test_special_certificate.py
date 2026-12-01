from typing import Never, cast

import pytest

from number_compiler.sequences.power_numbers.certificate import (
    FERMAT_SIX_ANNIHILATOR_METHOD,
    fermat_depth_certificate,
    mersenne_depth_certificate,
)
from number_compiler.sequences.power_numbers.fermat_order_witness import (
    F6_BASE_THREE_ANNIHILATOR,
)
from number_compiler.sequences.power_numbers.terminal_threshold import (
    SpecialTerminalThresholdResult,
    terminal_threshold_spec,
)


def test_admitted_depth_certificates_use_checked_sources() -> None:
    for n in (0, 1, 2):
        cert = fermat_depth_certificate(n)
        assert cert.status == "prime"
        assert cert.specialization_raw_squarings is None
        assert cert.carrier_enumeration == "not-performed"
    for n in (1, 2, 3):
        cert = fermat_depth_certificate(n)
        assert cert.method == "bounded-boolean-counter-full-coverage-pepin"
    # F1–F3 use the full-coverage source-counter Pepin certificate.
    f3 = fermat_depth_certificate(3)
    assert f3.status == "prime"
    assert f3.method == "bounded-boolean-counter-full-coverage-pepin"
    f6 = fermat_depth_certificate(6)
    assert f6.status == "composite"
    assert f6.method == FERMAT_SIX_ANNIHILATOR_METHOD
    assert f6.factor_witness is None
    assert f6.specialization_raw_squarings == (
        F6_BASE_THREE_ANNIHILATOR.exponent.bit_length() - 1 + 8
    )
    assert f6.construction_raw_squarings is None
    assert f6.carrier_enumeration == "not-performed"

    assert mersenne_depth_certificate(2).status == "prime"
    m3 = mersenne_depth_certificate(3)
    assert m3.status == "prime"
    assert m3.method == "terminal-threshold:explicit-small-mersenne"
    for p in (5, 7):
        cert = mersenne_depth_certificate(p)
        assert cert.status == "prime"
        assert cert.method == "terminal-threshold:mersenne-order-divisor-sqrt-bound"
        assert cert.specialization_raw_squarings is None
        assert cert.carrier_enumeration == "not-performed"
    # Composite exponents are still rejected by the cheap symbolic exponent theorem.
    assert mersenne_depth_certificate(9).status == "composite"


def test_prime_depth_metadata_is_attached_only_after_candidate_derived_target_proof() -> (
    None
):
    f2 = fermat_depth_certificate(2)
    f6 = fermat_depth_certificate(6)
    m9 = mersenne_depth_certificate(9)
    assert f2.target_depth == 0 and f2.quotient_classes == 2
    assert f6.status == m9.status == "composite"
    assert f6.target_depth is f6.quotient_classes is None
    assert m9.target_depth is m9.quotient_classes is None
    assert not hasattr(f6, "construction_states")
    assert not hasattr(m9, "construction_states")
    assert f2.source_counter_windows == 2
    assert f6.source_counter_windows is None


def test_certificate_module_has_no_reference_classifier_dependency() -> None:
    from pathlib import Path

    import number_compiler.sequences.power_numbers.certificate as module

    text = Path(module.__file__).read_text()
    for forbidden in (
        "pepin_test",
        "lucas_lehmer_test",
        "is_prime_u64",
        "bounded_candidate_image_filtration",
        "smallest_factor",
        "oracle_support",
        "tropical_ghost_flux",
    ):
        assert forbidden not in text


def test_proved_pass_metadata_does_not_materialize_the_image_filtration(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.arithmetic.polynomials.two_primary_filtration as filtration

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("full image-rank tuples entered compact PASS metadata")

    monkeypatch.setattr(filtration, "pure_two_primary_image_filtration", forbidden)
    f3 = fermat_depth_certificate(3)
    m7 = mersenne_depth_certificate(7)
    assert (f3.status, f3.quotient_classes, f3.target_depth) == ("prime", 5, 3)
    assert (m7.status, m7.quotient_classes, m7.target_depth) == ("prime", 7, 5)


def test_no_classical_policy_handles_unavailable_terminal_without_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import devtools.experiments.power_numbers.special_classical_ceiling as ceiling
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
    from number_compiler.sequences.power_numbers import certificate

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("disabled classical ceiling was called")

    def unavailable_terminal(
        family: str,
        parameter: int,
        *,
        max_candidate_bits: int,
        _prime_admission: object = None,
    ) -> SpecialTerminalThresholdResult:
        assert (_prime_admission is not None) == (family == "mersenne")
        spec = terminal_threshold_spec(family, parameter)
        assert spec.modulus_bits <= max_candidate_bits
        return SpecialTerminalThresholdResult(
            family,
            parameter,
            spec.prime_decision_level,
            "UNKNOWN",
            "unavailable-test-extractor",
            spec.modulus_bits,
        )

    monkeypatch.setattr(ceiling, "fermat_classical_ceiling", forbidden)
    monkeypatch.setattr(ceiling, "mersenne_classical_ceiling", forbidden)
    monkeypatch.setattr(certificate, "terminal_threshold_probe", unavailable_terminal)
    compiler = CanonicalSequenceCompiler()
    fermat = compiler.resolve_special_theorem(
        "fermat", 7, allow_classical_ceiling=False
    )
    mersenne = compiler.resolve_special_theorem(
        "mersenne", 131, allow_classical_ceiling=False
    )
    for result in (fermat, mersenne):
        assert result.primality is not None
        if not result.decided:
            assert result.primality.status == "unknown"
            assert (
                result.primality.method
                == "terminal-threshold:unavailable-test-extractor"
            )
            assert result.primality.specialization_raw_squarings is None


def test_no_classical_policy_preserves_independently_decided_branches() -> None:
    assert fermat_depth_certificate(3, allow_classical_ceiling=False).status == "prime"
    assert (
        mersenne_depth_certificate(7, allow_classical_ceiling=False).status == "prime"
    )
    assert (
        mersenne_depth_certificate(9, allow_classical_ceiling=False).status
        == "composite"
    )
    assert (
        fermat_depth_certificate(6, allow_classical_ceiling=False).status == "composite"
    )


def test_public_pass_resolver_avoids_materialized_filtration(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.arithmetic.polynomials.two_primary_filtration as filtration
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("public PASS path materialized full filtration")

    monkeypatch.setattr(filtration, "pure_two_primary_image_filtration", forbidden)
    result = CanonicalSequenceCompiler().resolve_special_theorem("fermat", 3)
    assert result.decided and result.primality is not None
    assert result.primality.status == "prime"


def test_classical_policy_requires_literal_bool() -> None:
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
    from number_compiler.sequences.power_numbers.theorem_query import (
        resolve_special_theorem,
    )

    with pytest.raises(TypeError):
        fermat_depth_certificate(4, allow_classical_ceiling=cast(bool, 1))
    with pytest.raises(TypeError):
        resolve_special_theorem("fermat", 4, allow_classical_ceiling=cast(bool, 1))
    with pytest.raises(TypeError):
        CanonicalSequenceCompiler().resolve_special_theorem(
            "fermat",
            4,
            allow_classical_ceiling=cast(bool, 1),
        )


def test_mersenne_exponent_gate_uses_exact_u64_primality_without_factor_scan(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.sequences.power_numbers.numbers as special_numbers

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("least-factor scan entered boolean exponent gate")

    monkeypatch.setattr(special_numbers, "smallest_factor", forbidden)
    assert special_numbers.mersenne_exponent_is_prime(2_147_483_647)
    assert not special_numbers.mersenne_exponent_is_prime(2_147_483_645)


def test_direct_mersenne_certificate_rejects_unbounded_exponent_factor_search(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.sequences.power_numbers.numbers as special_numbers

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("unbounded exponent factor search entered certificate")

    monkeypatch.setattr(special_numbers, "smallest_factor", forbidden)
    unresolved = mersenne_depth_certificate(
        (1 << 64) + 13, max_candidate_bits=(1 << 64) + 20
    )
    assert unresolved.status == "unknown"
    assert unresolved.method == "exponent-gate-budget"
    assert not unresolved.scalable_construction

    even = mersenne_depth_certificate((1 << 64) + 2, max_candidate_bits=(1 << 64) + 20)
    assert even.status == "composite"
    assert even.method == "composite-exponent-small-factor"


def test_direct_special_certificates_reject_symbolic_width_before_large_shift() -> None:
    with pytest.raises(ValueError, match="candidate exceeds max_candidate_bits"):
        fermat_depth_certificate(1_000_000)
    with pytest.raises(ValueError, match="candidate exceeds max_candidate_bits"):
        mersenne_depth_certificate(1_000_001)


def test_special_certificate_indices_reject_coercible_nonintegers() -> None:
    for malformed in (True, 1.0, 1.5):
        with pytest.raises(TypeError, match="must be an integer"):
            fermat_depth_certificate(cast(int, malformed))
        with pytest.raises(TypeError, match="must be an integer"):
            mersenne_depth_certificate(cast(int, malformed))


def test_removed_recurrence_policy_cannot_be_enabled_even_after_cache_hit() -> None:
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
    from number_compiler.sequences.power_numbers.theorem_query import (
        resolve_special_theorem,
    )

    compiler = CanonicalSequenceCompiler()
    assert compiler.resolve_special_theorem("fermat", 3).decided
    for resolve in (resolve_special_theorem, compiler.resolve_special_theorem):
        with pytest.raises(ValueError):
            resolve("fermat", 3, allow_classical_ceiling=True)
    for certify in (fermat_depth_certificate, mersenne_depth_certificate):
        with pytest.raises(ValueError):
            certify(3, allow_classical_ceiling=True)
