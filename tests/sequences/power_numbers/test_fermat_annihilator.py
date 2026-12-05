"""Source-bound Fermat annihilator admission and its theorem consumer."""

from dataclasses import replace
from math import gcd, isqrt

import pytest

from number_compiler.sequences.power_numbers.certificate import (
    FERMAT_FIVE_BINOMIAL_FACTOR,
    FERMAT_SIX_JOINT_CHARACTER_METHOD,
    fermat_depth_certificate,
)
from number_compiler.sequences.power_numbers.fermat_order_witness import (
    F6_BASE_THREE_ANNIHILATOR,
    verifies_fermat_composite,
)
from number_compiler.sequences.power_numbers.theorem_query import (
    resolve_special_theorem,
)
from tests.support.private_attributes import private_test_attribute


@pytest.mark.parametrize(
    ("index", "base", "order", "prime_divisors"),
    [
        (5, 3, 11_167_360, (2, 5, 17_449)),
        (5, 5, 6_700_416, (2, 3, 17_449)),
        (6, 3, 10_293_904_460_540_160, (2, 3, 5, 17, 47, 373, 2_998_279)),
        (6, 5, 14_411_466_244_756_224, (2, 3, 7, 17, 47, 373, 2_998_279)),
    ],
)
def test_supplied_orders_are_minimal_by_independent_prime_divisor_checks(
    index: int, base: int, order: int, prime_divisors: tuple[int, ...]
) -> None:
    modulus = (1 << (1 << index)) + 1
    assert pow(base, order, modulus) == 1
    remaining = order
    for divisor in prime_divisors:
        assert all(divisor % trial for trial in range(2, isqrt(divisor) + 1))
        assert remaining % divisor == 0
        assert pow(base, order // divisor, modulus) != 1
        while remaining % divisor == 0:
            remaining //= divisor
    assert remaining == 1


def test_preissued_annihilator_is_checked_without_asserting_minimal_order() -> None:
    evidence = F6_BASE_THREE_ANNIHILATOR
    modulus = (1 << 64) + 1
    assert gcd(evidence.exponent, modulus - 1) == 256
    assert pow(evidence.base, evidence.exponent, modulus) == 1
    assert pow(evidence.base, 256, modulus) != 1
    assert verifies_fermat_composite(evidence)
    for changed in (
        replace(evidence, index=5),
        replace(evidence, base=5),
        replace(evidence, exponent=evidence.exponent - 1),
        replace(evidence, exponent=0),
        replace(evidence, exponent=1 << 64),
    ):
        assert not verifies_fermat_composite(changed)
    for field, value in (("index", 6.0), ("base", 3.0), ("exponent", True)):
        changed = replace(evidence)
        object.__setattr__(changed, field, value)
        assert not verifies_fermat_composite(changed)


def test_live_theorem_consumer_uses_only_admitted_source() -> None:
    result = resolve_special_theorem("fermat", 6)
    assert result.primality is not None
    assert result.primality.status == "composite"
    assert result.primality.method == FERMAT_SIX_JOINT_CHARACTER_METHOD
    assert result.primality.specialization_raw_squarings == 17
    assert result.factor_witness is None
    assert fermat_depth_certificate(5).factor_witness == FERMAT_FIVE_BINOMIAL_FACTOR
    assert (
        resolve_special_theorem("fermat", 6, use_terminal_certificate=False).primality
        is None
    )


def test_f4_source_rotation_uses_only_issued_export_or_counted_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.power_numbers import fermat_order_witness as owner
    from number_compiler.sequences.power_numbers.certificate import (
        FERMAT_FOUR_SIGNED_ROTATION_METHOD,
    )

    evidence = owner.F4_BASE_THREE_SIGNED_ROTATION
    read_anchor = private_test_attribute(owner, "_read_fermat_four_anchor")
    assert callable(read_anchor)
    payload: object = read_anchor()
    assert isinstance(payload, bytes)
    assert owner.decode_fermat_four_anchor(payload) == evidence
    assert pow(3, 1 << 11, 65537) == 65529 == pow(2, 19, 65537)
    phase = evidence.phase
    for expected in (6, 12, 24, 16):
        phase = 2 * phase % 32
        assert phase == expected
    with monkeypatch.context() as patch:

        def forbid_replay(*_args: object) -> None:
            raise AssertionError("issued source export was replayed")

        patch.setattr(owner, "_pow_mod", forbid_replay)
        assert owner.check_fermat_signed_rotation(evidence) == (True, 0)
        result = fermat_depth_certificate(4)
        assert result.status == "prime"
        assert result.method == FERMAT_FOUR_SIGNED_ROTATION_METHOD
        assert result.scalable_construction
        assert result.specialization_raw_squarings == 0
    for corrupt in (b"", payload + b" ", payload.replace(b"65529", b"65528")):
        with pytest.raises(ValueError, match="proof export"):
            owner.decode_fermat_four_anchor(corrupt)
        with monkeypatch.context() as patch:
            patch.setattr(owner, "_read_fermat_four_anchor", lambda data=corrupt: data)
            assert owner.check_fermat_signed_rotation(evidence) == (True, 11)
            fallback = fermat_depth_certificate(4)
            assert fallback.status == "prime"
            assert not fallback.scalable_construction
            assert fallback.construction_raw_squarings == 11
            assert fallback.specialization_raw_squarings == 0
    with monkeypatch.context() as patch:
        patch.setattr(owner, "_read_fermat_four_anchor", lambda: None)
        assert owner.check_fermat_signed_rotation(evidence) == (True, 11)
    for changed in (
        replace(evidence, index=5),
        replace(evidence, base=5),
        replace(evidence, anchor_level=10),
        replace(evidence, phase=18),
        replace(evidence, phase=32),
    ):
        assert not owner.check_fermat_signed_rotation(changed)[0]
    for field, value in (("index", True), ("base", 3.0), ("phase", False)):
        changed = replace(evidence)
        object.__setattr__(changed, field, value)
        assert not owner.check_fermat_signed_rotation(changed)[0]
    with pytest.raises(ValueError, match="max_candidate_bits"):
        fermat_depth_certificate(4, max_candidate_bits=16)


def test_f4_warm_theorem_retains_issued_certificate_and_rejects_mutation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
    from number_compiler.projection.output_quotient import SpecialBranchMask
    from number_compiler.sequences.power_numbers import fermat_order_witness as owner

    compiler = CanonicalSequenceCompiler()
    first = compiler.resolve_special_theorem("fermat", 4)
    assert first.primality is not None and first.primality.status == "prime"

    def forbidden() -> None:
        raise AssertionError("warm certificate reread the source anchor")

    monkeypatch.setattr(owner, "_read_fermat_four_anchor", forbidden)
    again = compiler.resolve_special_theorem("fermat", 4)
    assert again == first
    enriched = compiler.resolve_special_theorem("fermat", 4, collect_etale_factor=True)
    assert enriched.primality == first.primality
    assert enriched.factor_query_status == "not-applicable"
    assert enriched.etale_ring_multiplications is None
    refine = private_test_attribute(compiler, "_refine_special_constraint_mask")
    assert callable(refine)
    with pytest.raises(ValueError):
        refine("fermat", 4, SpecialBranchMask(0b10))
    key = ("fermat", 4, 0, False, True, False, 0)
    cache = private_test_attribute(compiler, "_theorem_cache")
    put = private_test_attribute(cache, "__setitem__")
    assert callable(put)
    put(
        key,
        replace(
            first, primality=replace(first.primality, construction_raw_squarings=1)
        ),
    )
    with pytest.raises(ValueError, match="invalid cached Fermat"):
        compiler.resolve_special_theorem("fermat", 4)


def test_f4_unavailable_rotation_retains_unknown_cache(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
    from number_compiler.sequences.power_numbers import fermat_order_witness as owner

    def unavailable(_evidence: owner.FermatSignedRotationEvidence) -> tuple[bool, int]:
        return False, 0

    monkeypatch.setattr(owner, "check_fermat_signed_rotation", unavailable)
    monkeypatch.setattr(owner, "check_fermat_four_joint_rotation", unavailable)
    compiler = CanonicalSequenceCompiler()
    first = compiler.resolve_special_theorem("fermat", 4)
    assert first.primality is not None and first.primality.status == "unknown"
    assert compiler.resolve_special_theorem("fermat", 4) == first
