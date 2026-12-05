import pytest

from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.sequences.power_numbers.certificate import (
    FERMAT_SIX_JOINT_CHARACTER_METHOD,
    MERSENNE_ELEVEN_CHARACTER_METHOD,
)
from number_compiler.sequences.power_numbers.etale_factor import (
    fermat_additive_etale_frobenius_probe,
    mersenne_additive_etale_frobenius_probe,
)
from number_compiler.sequences.power_numbers.terminal_threshold import (
    SpecialTerminalThresholdResult,
    mersenne_terminal_threshold_spec,
)


@pytest.fixture
def unavailable_mersenne_terminal(monkeypatch: pytest.MonkeyPatch) -> None:
    from number_compiler.sequences.power_numbers import certificate

    def unavailable(
        family: str,
        parameter: int,
        *,
        max_candidate_bits: int,
        _prime_admission: object = None,
    ) -> SpecialTerminalThresholdResult:
        assert family == "mersenne"
        assert (_prime_admission is not None) == (family == "mersenne")
        spec = mersenne_terminal_threshold_spec(parameter)
        assert spec.modulus_bits <= max_candidate_bits
        return SpecialTerminalThresholdResult(
            family,
            parameter,
            spec.prime_decision_level,
            "UNKNOWN",
            "unavailable-test-extractor",
            spec.modulus_bits,
        )

    monkeypatch.setattr(certificate, "terminal_threshold_probe", unavailable)


@pytest.mark.parametrize("p,factor", [(11, 23), (23, 47), (83, 167), (131, 263)])
def test_exact_coefficient_factor_leaks(p: int, factor: int) -> None:
    probe = mersenne_additive_etale_frobenius_probe(p)
    assert probe.nontrivial_gcds == (factor,)
    assert probe.candidate_modulus % factor == 0
    assert probe.composite_witness and not probe.prime_certificate
    assert probe.factor_enumeration == 0
    assert probe.ring_multiplications > p
    compiler = CanonicalSequenceCompiler()
    result = compiler.resolve_special_theorem("mersenne", p, collect_etale_factor=True)
    assert result.decided
    assert result.factor_witness == factor
    if p != 11:
        quotient = result.quotient_factor
        assert (
            quotient is not None
            and quotient.factor * quotient.cofactor == probe.candidate_modulus
        )
        assert quotient.products > 0 and result.etale_ring_multiplications is None
    else:
        assert result.etale_ring_multiplications == probe.ring_multiplications
    assert (
        compiler.resolve_special_theorem("mersenne", p, collect_etale_factor=True)
        is result
    )


def test_unrequested_factor_probe_never_runs_for_unknown(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.sequences.power_numbers.etale_factor as owner

    def forbidden(*args: object, **kwargs: object) -> None:
        pytest.fail("unresolved compact query ran a ring power")

    monkeypatch.setattr(owner, "mersenne_additive_etale_frobenius_probe", forbidden)
    result = CanonicalSequenceCompiler().resolve_special_theorem(
        "mersenne", 13, use_terminal_certificate=False, allow_classical_ceiling=False
    )
    assert not result.decided
    assert result.factor_witness is None and result.etale_ring_multiplications is None


def test_prime_controls_and_fermat_composites() -> None:
    for p in (5, 7, 13, 31):
        probe = mersenne_additive_etale_frobenius_probe(p)
        assert not probe.composite_witness and not probe.prime_certificate
        assert not probe.nontrivial_gcds
    for n in (3, 4, 5, 6):
        fermat_probe = fermat_additive_etale_frobenius_probe(n)
        assert fermat_probe.composite_witness == (n >= 5)
        assert not fermat_probe.prime_certificate


def test_composite_exponent_factor_survives_constraint_only_result() -> None:
    compiler = CanonicalSequenceCompiler()
    assert compiler.resolve_special_theorem("mersenne", 12).decided
    result = compiler.resolve_special_theorem("mersenne", 12, collect_etale_factor=True)
    assert result.composite_exponent_factor is not None
    assert result.composite_exponent_factor.exponent == 2
    assert result.etale_ring_multiplications is None


@pytest.mark.usefixtures("unavailable_mersenne_terminal")
def test_unknown_factor_cache_does_not_mask_a_later_proof(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.power_numbers import mersenne_character

    compiler = CanonicalSequenceCompiler()
    with monkeypatch.context() as absent:

        def unavailable(_value: object) -> None:
            return None

        absent.setattr(mersenne_character, "issued_mersenne_character", unavailable)
        result = compiler.resolve_special_theorem(
            "mersenne",
            11,
            collect_etale_factor=True,
            allow_classical_ceiling=False,
            max_factor_products=0,
        )
    assert not result.decided
    assert compiler.resolve_special_theorem(
        "mersenne", 11, collect_etale_factor=True
    ).decided
    resolved = compiler.resolve_special_theorem(
        "mersenne",
        11,
        collect_etale_factor=True,
        allow_classical_ceiling=False,
    )
    assert resolved.decided and resolved.factor_witness == 23


def test_every_nontrivial_small_etale_root_prints_a_factor() -> None:
    from number_compiler.sequences.power_numbers.etale_factor import (
        factor_from_etale_root,
    )

    for modulus in range(3, 100):
        for defect in range(modulus):
            if defect * (defect + 2) % modulus:
                continue
            factor = factor_from_etale_root(modulus, defect)
            if defect not in (0, modulus - 2):
                assert factor is not None
            if factor is not None:
                assert 1 < factor < modulus
                assert modulus % factor == 0
    with pytest.raises(ValueError, match="not a quadratic"):
        factor_from_etale_root(2047, 1)
    with pytest.raises(ValueError, match="canonical"):
        factor_from_etale_root(2047, 2047)
    with pytest.raises(TypeError, match="exact integers"):
        factor_from_etale_root(2047, True)


def test_known_factor_prints_with_zero_new_product_budget(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.power_numbers import etale_factor

    compiler = CanonicalSequenceCompiler()
    result = compiler.resolve_special_theorem("mersenne", 11, collect_etale_factor=True)
    assert result.factor_witness == 23

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("already available factor triggered another ring power")

    monkeypatch.setattr(etale_factor, "_quadratic_power_pair", forbidden)
    reused = compiler.resolve_special_theorem(
        "mersenne", 11, collect_etale_factor=True, max_factor_products=0
    )
    assert reused is result
    assert reused.primality is not None and reused.primality.status == "composite"
    assert reused.primality.specialization_raw_squarings is None


@pytest.mark.usefixtures("unavailable_mersenne_terminal")
def test_no_split_is_cached_without_becoming_a_prime_certificate(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.power_numbers import etale_factor

    compiler = CanonicalSequenceCompiler()
    result = compiler.resolve_special_theorem("mersenne", 13, collect_etale_factor=True)
    assert not result.decided and result.factor_query_status == "no-split"

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("cached no-split result replayed the probe")

    monkeypatch.setattr(etale_factor, "_quadratic_power_pair", forbidden)
    assert (
        compiler.resolve_special_theorem("mersenne", 13, collect_etale_factor=True)
        is result
    )


@pytest.mark.parametrize("family,parameter", [("fermat", 6), ("mersenne", 11)])
@pytest.mark.usefixtures("unavailable_mersenne_terminal")
def test_factor_enriches_cached_primality_without_terminal_reconstruction(
    family: str, parameter: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.sequences.power_numbers import etale_factor, theorem_query

    compiler = CanonicalSequenceCompiler()
    is_fermat = family == "fermat"
    base = compiler.resolve_special_theorem(family, parameter)
    assert base.decided
    assert base.factor_witness is None
    assert base.factor_query_status == "not-requested"
    assert base.primality is not None and base.primality.status == "composite"
    assert base.primality.method == (
        FERMAT_SIX_JOINT_CHARACTER_METHOD
        if is_fermat
        else MERSENNE_ELEVEN_CHARACTER_METHOD
    )
    expected = theorem_query.resolve_special_theorem(
        family, parameter, collect_etale_factor=True
    )

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("factor demand repeated the cached terminal constructor")

    monkeypatch.setattr(theorem_query, "resolve_special_theorem", forbidden)
    assert compiler.resolve_special_theorem(family, parameter) is base
    with monkeypatch.context() as guard:
        guard.setattr(etale_factor, "_quadratic_power_pair", forbidden)
        refused = compiler.resolve_special_theorem(
            family,
            parameter,
            collect_etale_factor=True,
            max_factor_products=0,
        )
    assert refused.source_guard.failure_bit is base.source_guard.failure_bit
    assert refused.factor_witness is None and refused.etale_ring_multiplications is None
    assert refused.factor_query_status == "product-budget-exceeded"
    result = compiler.resolve_special_theorem(
        family, parameter, collect_etale_factor=True
    )
    assert result.decided and expected.decided
    assert result.factor_witness == expected.factor_witness
    assert result.factor_query_status == expected.factor_query_status
    assert expected.etale_ring_multiplications is not None
    assert result.etale_ring_multiplications == expected.etale_ring_multiplications > 0
    if result.factor_witness is not None:
        candidate = (
            (1 << (1 << parameter)) + 1 if family == "fermat" else (1 << parameter) - 1
        )
        assert 1 < result.factor_witness < candidate
        assert candidate % result.factor_witness == 0
        assert result.projection_method == "additive-etale-coefficient-gcd"
    else:
        assert is_fermat and result.factor_query_status == "no-split"
        assert result.source_guard.failure_bit is True
        assert result.primality is base.primality
        assert result.primality is not None
        assert result.primality.specialization_raw_squarings == 17
    assert base.factor_witness is None and base.etale_ring_multiplications is None
    monkeypatch.setattr(etale_factor, "_quadratic_power_pair", forbidden)
    assert (
        compiler.resolve_special_theorem(
            family,
            parameter,
            collect_etale_factor=True,
        )
        is result
    )
    with pytest.raises(ValueError, match="candidate exceeds"):
        compiler.resolve_special_theorem(
            family, parameter, collect_etale_factor=True, max_candidate_bits=1
        )


def test_factor_reuse_respects_terminal_policy(monkeypatch: pytest.MonkeyPatch) -> None:
    from number_compiler.sequences.power_numbers import theorem_query

    compiler = CanonicalSequenceCompiler()
    compiler.resolve_special_theorem("mersenne", 13, use_terminal_certificate=False)
    called: list[bool] = []
    original = theorem_query.resolve_special_theorem

    def observed(*args: object, **kwargs: object) -> None:
        called.append(True)
        raise RuntimeError("different policy requires its own constructor")

    monkeypatch.setattr(theorem_query, "resolve_special_theorem", observed)
    with pytest.raises(RuntimeError, match="different policy"):
        compiler.resolve_special_theorem("mersenne", 13, collect_etale_factor=True)
    assert called == [True]
    monkeypatch.setattr(theorem_query, "resolve_special_theorem", original)


@pytest.mark.parametrize("factor_first", [False, True])
def test_signed_fermat_factor_retains_authority_across_demands(
    factor_first: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.sequences.power_numbers import (
        certificate,
        etale_factor,
        theorem_query,
    )

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("signed Fermat factor opened a terminal or étale replay")

    monkeypatch.setattr(certificate, "terminal_threshold_probe", forbidden)
    monkeypatch.setattr(
        etale_factor, "fermat_additive_etale_frobenius_probe", forbidden
    )
    compiler = CanonicalSequenceCompiler()
    first = compiler.resolve_special_theorem(
        "fermat", 5, collect_etale_factor=factor_first, max_factor_products=0
    )
    monkeypatch.setattr(theorem_query, "resolve_special_theorem", forbidden)
    second = compiler.resolve_special_theorem(
        "fermat", 5, collect_etale_factor=not factor_first, max_factor_products=0
    )
    plain, factor = (second, first) if factor_first else (first, second)
    assert plain.primality is factor.primality
    assert plain.primality is not None and plain.primality.status == "composite"
    witness = factor.factor_witness
    assert witness == 641 and plain.factor_witness == witness
    assert plain.factor_query_status == "not-requested"
    assert factor.factor_query_status == "available"
    assert factor.etale_ring_multiplications is None
    assert ((1 << 32) + 1) % witness == 0


@pytest.mark.parametrize("forged", [643, 6700417])
def test_fermat_factor_reuse_checks_policy_budget_and_witness(forged: int) -> None:
    compiler = CanonicalSequenceCompiler()
    assert not compiler.resolve_special_theorem(
        "fermat", 5, use_terminal_certificate=False
    ).decided
    base = compiler.resolve_special_theorem("fermat", 5)
    assert base.factor_witness == 641 and base.primality is not None
    restricted = compiler.resolve_special_theorem(
        "fermat", 5, use_terminal_certificate=False, collect_etale_factor=False
    )
    assert restricted.primality is None and restricted.factor_witness is None
    with pytest.raises(ValueError, match="candidate exceeds"):
        compiler.resolve_special_theorem("fermat", 5, max_candidate_bits=32)
    object.__setattr__(base.primality, "factor_witness", forged)
    object.__setattr__(base, "factor_witness", forged)
    with pytest.raises(ValueError, match="invalid cached Fermat terminal factor"):
        compiler.resolve_special_theorem("fermat", 5, collect_etale_factor=True)
