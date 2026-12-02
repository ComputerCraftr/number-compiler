"""Independent controls for proper divisors from polynomial quotients."""

from __future__ import annotations

from math import gcd

import pytest

from number_compiler.sequences.power_numbers.factored_quotient import (
    fermat_factored_quotient,
    mersenne_factored_quotient,
    mersenne_polynomial_quotient,
)


@pytest.mark.parametrize(("index", "k", "factor"), [(5, 1, 641), (12, 0, 114689)])
def test_fermat_conjugate_norm_factor(index: int, k: int, factor: int) -> None:
    result = fermat_factored_quotient(index)
    assert result is not None
    modulus = (1 << (1 << index)) + 1
    assert result.factor == factor and result.factor * result.cofactor == modulus
    assert result.source_kind == f"signed-cubic-dyadic-k{k}"
    receiving = 1 << (1 << k)
    polynomial = sum(value * receiving**i for i, value in enumerate(result.source))
    assert gcd(polynomial, modulus) == 1
    assert result.products > 0 and result.norm_levels >= index - k
    assert fermat_factored_quotient(index, max_products=result.products - 1) is None
    assert fermat_factored_quotient(index, max_products=result.products) == result


@pytest.mark.parametrize(
    ("exponent", "factor"),
    [(11, 23), (23, 47), (47, 2351), (79, 2687), (113, 23279), (131, 263)],
)
def test_mersenne_geometric_quotient_factors(exponent: int, factor: int) -> None:
    result = mersenne_factored_quotient(exponent)
    assert result is not None
    modulus = (1 << exponent) - 1
    assert result.family == "mersenne" and result.parameter == exponent
    assert result.factor == factor and result.factor * result.cofactor == modulus
    assert result.source_kind == "geometric-euclid-pivot"
    assert result.pivots and result.products
    assert (
        mersenne_factored_quotient(exponent, max_products=result.products - 1) is None
    )
    assert mersenne_factored_quotient(exponent, max_products=result.products) == result


@pytest.mark.parametrize(
    ("exponent", "source", "factor"), [(23, (40, 7), 47), (131, (256, 7), 263)]
)
def test_source_at_one_keeps_root_one_factor(
    exponent: int, source: tuple[int, ...], factor: int
) -> None:
    result = mersenne_polynomial_quotient(exponent, source)
    assert result is not None
    assert result.factor == factor
    assert result.source_kind == "source-at-one"
    assert result.factor * result.cofactor == (1 << exponent) - 1


def test_mersenne_scalar_whole_modulus_and_unit_are_inconclusive() -> None:
    assert mersenne_polynomial_quotient(11, (-1, 1)) is None
    assert mersenne_polynomial_quotient(11, (0, 1)) is None
    assert mersenne_factored_quotient(7) is None
    assert mersenne_factored_quotient(13) is None


def test_strict_budgets_and_source_guards() -> None:
    assert fermat_factored_quotient(5, max_products=0) is None
    assert mersenne_factored_quotient(47, max_products=1) is None
    with pytest.raises(ValueError, match="candidate"):
        fermat_factored_quotient(12, max_candidate_bits=4096)
    with pytest.raises(ValueError, match="candidate"):
        mersenne_factored_quotient(113, max_candidate_bits=112)
    with pytest.raises(ValueError, match="max_products"):
        mersenne_factored_quotient(11, max_products=-1)
    for source in ((), (1,), (0, 1, 2, 3, 4, 5, 6), (0, 0), (0, True)):
        with pytest.raises(ValueError, match="source"):
            mersenne_polynomial_quotient(11, source)


def test_issued_factor_rejects_foreign_and_mutated_evidence() -> None:
    from number_compiler.sequences.power_numbers.factored_quotient import (
        FactoredQuotient,
    )

    with pytest.raises(TypeError, match="checked issuer"):
        FactoredQuotient()
    issued = mersenne_factored_quotient(47)
    assert issued is not None
    issued.validate()
    object.__setattr__(issued, "parameter", 79)
    with pytest.raises(ValueError, match="changed or is foreign"):
        issued.validate()
    foreign = object.__new__(FactoredQuotient)
    with pytest.raises(ValueError, match="changed or is foreign"):
        foreign.validate()


def test_fraction_free_division_does_not_invert_euclidean_pivots(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import builtins

    from number_compiler.sequences.power_numbers import factored_quotient

    inverse_calls: list[tuple[int, int]] = []

    def count_inverse(base: int, exponent: int, modulus: int) -> int:
        if exponent == -1:
            inverse_calls.append((base, modulus))
        return builtins.pow(base, exponent, modulus)

    monkeypatch.setattr(factored_quotient, "pow", count_inverse, raising=False)
    result = mersenne_polynomial_quotient(47, (-2, 0, -2, 1))
    assert result is not None and result.factor == 2351 and result.pivots > 1
    assert inverse_calls == [(1, (1 << 47) - 1)]


def test_scalar_full_and_unit_outputs_do_not_authorize_a_factor() -> None:
    assert mersenne_polynomial_quotient(11, (-1, 1)) is None
    assert mersenne_polynomial_quotient(11, (0, 1)) is None
    assert mersenne_factored_quotient(7) is None
    assert mersenne_factored_quotient(13) is None
    assert fermat_factored_quotient(4) is None
