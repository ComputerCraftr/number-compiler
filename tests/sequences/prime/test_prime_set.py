import pytest

from number_compiler.sequences.prime.set import (
    AdditiveTranslation,
    MultiplicativeSetOperator,
    PrimeBlockSummary,
    composite_convolution,
    project_odd_prime_block,
)
from tests.support.oeis import oeis_rows


def test_multiplicative_convolution_is_exact_without_prime_table() -> None:
    primes = {value for _, value in oeis_rows("A000040") if value <= 30}
    for n in range(2, 31):
        assert composite_convolution(n) == (n not in primes)


def test_machine_word_membership_avoids_trial_division(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.prime import set as prime_set

    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("machine-word membership must not trial-divide")

    monkeypatch.setattr(prime_set, "smallest_factor", forbidden)
    assert not composite_convolution((1 << 61) - 1)
    assert composite_convolution(341_550_071_728_321)
    assert composite_convolution((1 << 64) - 1)
    assert not MultiplicativeSetOperator.at((1 << 61) - 1).contains(0)


def test_large_machine_word_factor_search_keeps_exact_witnesses() -> None:
    from number_compiler.arithmetic.number_theory import smallest_factor

    assert smallest_factor((1 << 61) - 1) is None
    composite = 641 * 6_700_417
    assert smallest_factor(composite) == 641
    assert smallest_factor(composite, max_divisor=100) is None
    assert smallest_factor(composite, max_divisor=641) == 641


def test_symbolic_translation_is_additive_monoid() -> None:
    op = MultiplicativeSetOperator.at(123)
    assert op.translate(17).translate(29) == op.translate(46)
    symbolic = AdditiveTranslation.power_of_two(1_000_000)
    huge = op.translate(symbolic)
    assert huge.operator_nodes == 1
    assert huge.description_bits < 128
    doubled = symbolic.then(symbolic)
    assert doubled.pow2_exponents == (1_000_001,)


def test_prime_summary_monoid() -> None:
    a = PrimeBlockSummary(4, 1, 2)
    b = PrimeBlockSummary(3, 2, 0)
    c = PrimeBlockSummary(5, 0, None)
    assert a.then(b) == PrimeBlockSummary(7, 3, 2)
    assert a.then(b).then(c) == a.then(b.then(c))


def test_prime_projection_reproduces_first_hole_and_canonical_lane_counts() -> None:
    p = 9_999_991
    expected = {
        16: (40, 17),
        64: (132, 54),
        256: (429, 150),
        1024: (1071, 317),
        4096: (1581, 446),
    }
    for length, (natural, canonical) in expected.items():
        projection = project_odd_prime_block(p + 2, length)
        assert projection.natural_lanes == natural
        assert len(projection.canonical_lanes) == canonical
    projection = project_odd_prime_block(p + 2, 64)
    assert projection.summary.first == 13
    assert p + 2 + 2 * projection.summary.first == 10_000_019


def test_prime_projection_discovers_irreducible_factor_basis() -> None:
    projection = project_odd_prime_block(9_999_993, 4096)
    factors = [lane.factor for lane in projection.canonical_lanes]
    assert 3 in factors and 5 in factors and 7 in factors
    assert 9 not in factors and 15 not in factors and 21 not in factors
    # No retained lane is dominated by an earlier retained period.
    for i, lane in enumerate(projection.canonical_lanes):
        for prior in projection.canonical_lanes[:i]:
            assert not (
                lane.factor % prior.factor == 0
                and lane.phase % prior.factor == prior.phase
            )


def test_canonical_u64_prime_predicate_handles_strong_pseudoprime_regression() -> None:
    from number_compiler.sequences.prime.set import is_prime_u64

    assert is_prime_u64(2) and is_prime_u64(4_294_967_291)
    assert not is_prime_u64(1)
    assert not is_prime_u64(341_550_071_728_321)
    assert not is_prime_u64((1 << 64) - 1)
