"""Independent controls for proper divisors from polynomial quotients."""

from __future__ import annotations

from math import gcd

import pytest

from number_compiler.sequences.power_numbers.factored_quotient import (
    fermat_factored_quotient,
    fermat_predecessor_quotient,
    mersenne_factored_quotient,
    mersenne_polynomial_quotient,
    mersenne_predecessor_quotient,
)
from number_compiler.sequences.power_numbers.predecessor_source import PredecessorRecipe
from tests.support.private_attributes import private_test_attribute


@pytest.mark.parametrize(("index", "k", "factor"), [(5, 0, 641), (12, 0, 114689)])
def test_fermat_conjugate_norm_factor(index: int, k: int, factor: int) -> None:
    result = fermat_factored_quotient(index)
    assert result is not None
    modulus = (1 << (1 << index)) + 1
    assert result.factor == factor and result.factor * result.cofactor == modulus
    assert result.source_kind == f"predecessor-dyadic-k{k}"
    receiving = 1 << (1 << k)
    polynomial = sum(value * receiving**i for i, value in enumerate(result.source))
    assert gcd(polynomial, modulus) == 1
    assert result.products > 0 and result.norm_levels >= index - k
    assert fermat_factored_quotient(index, max_products=result.products - 1) is None
    assert fermat_factored_quotient(index, max_products=result.products) == result


@pytest.mark.parametrize(
    ("exponent", "factor"),
    [
        (11, 23),
        (23, 47),
        (47, 2351),
        (73, 439),
        (79, 2687),
        (113, 3391),
        (131, 263),
        (181, 43441),
        (223, 18287),
        (233, 1399),
    ],
)
def test_mersenne_geometric_quotient_factors(exponent: int, factor: int) -> None:
    result = mersenne_factored_quotient(exponent)
    assert result is not None
    modulus = (1 << exponent) - 1
    assert result.family == "mersenne" and result.parameter == exponent
    assert result.factor == factor and result.factor * result.cofactor == modulus
    assert result.source_kind in ("source-at-one", "geometric-euclid-pivot")
    assert result.source_recipe is not None
    assert result.products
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
    assert fermat_factored_quotient(4) is None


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


def _recipe(k: int, *specifications: tuple[int, int, bool, int]) -> PredecessorRecipe:
    from number_compiler.sequences.power_numbers.predecessor_source import (
        PredecessorTerm,
        predecessor_recipe,
        predecessor_source,
    )

    return predecessor_recipe(
        tuple(
            PredecessorTerm(predecessor_source(h, shift, k=k), sign, reflected)
            for h, shift, reflected, sign in specifications
        )
    )


@pytest.mark.parametrize(
    ("exponent", "expected", "k", "specifications"),
    [
        (47, 2351, 0, ((3, 1, False, 1), (5, 1, False, -1))),
        (73, 439, 0, ((5, 4, False, 1),)),
        (79, 2687, 2, ((5, 4, False, 1),)),
        (113, 23279, 0, ((3, 2, False, 1), (3, 1, False, 1))),
        (181, 43441, 3, ((5, 4, False, 1),)),
        (223, 18287, 0, ((3, 2, False, 1), (5, 4, False, 1))),
        (233, 1399, 0, ((3, 2, False, 1),)),
    ],
)
def test_each_named_predecessor_issues_factor(
    exponent: int,
    expected: int,
    k: int,
    specifications: tuple[tuple[int, int, bool, int], ...],
) -> None:
    recipe = _recipe(k, *specifications)
    result = mersenne_predecessor_quotient(exponent, recipe)
    assert result is not None and result.factor == expected
    assert result.factor * result.cofactor == (1 << exponent) - 1
    assert result.source_recipe is recipe
    assert result.predecessor_sources == tuple(term.source for term in recipe.terms)
    assert result.products <= 4096


@pytest.mark.parametrize(
    ("index", "expected", "k", "specifications"),
    [
        (5, 641, 1, ((3, 2, False, 1), (3, 1, False, -1))),
        (12, 114689, 0, ((3, 2, False, 1), (3, 1, False, 1))),
    ],
)
def test_specific_fermat_predecessor_norms(
    index: int,
    expected: int,
    k: int,
    specifications: tuple[tuple[int, int, bool, int], ...],
) -> None:
    recipe = _recipe(k, *specifications)
    result = fermat_predecessor_quotient(index, recipe)
    assert result is not None and result.factor == expected
    modulus = (1 << (1 << index)) + 1
    assert result.factor * result.cofactor == modulus
    y = 1 << (1 << k)
    assert (
        gcd(
            sum(coefficient * y**i for i, coefficient in enumerate(recipe.numerator)),
            modulus,
        )
        == 1
    )
    assert result.source_recipe is recipe


def test_powered_geometric_action_matches_literal_companion() -> None:
    from random import Random

    from number_compiler.sequences.power_numbers import factored_quotient

    geometric = private_test_attribute(factored_quotient, "_geometric_polynomial")
    work = private_test_attribute(factored_quotient, "_Work")
    assert callable(geometric) and callable(work)

    random = Random(11347)
    modulus = 127
    for _ in range(160):
        degree = random.randrange(1, 6)
        source = [random.randrange(modulus) for _ in range(degree)] + [1]
        inverse = random.randrange(1, modulus)
        exponent = random.randrange(1, 100)
        power = [1] + [0] * (degree - 1)
        expected = [0] * degree
        for _ in range(exponent):
            expected = [(a + b) % modulus for a, b in zip(expected, power, strict=True)]
            top = power[-1]
            power = [
                ((power[i - 1] if i else 0) - top * source[i]) * inverse % modulus
                for i in range(degree)
            ]
        while expected and expected[-1] == 0:
            expected.pop()
        got: object = geometric(exponent, source, inverse, modulus, work(100000))
        assert got == expected


def test_common_denominator_and_recipe_mutations_fail_closed() -> None:
    from number_compiler.sequences.power_numbers.predecessor_source import (
        PredecessorRecipe,
        PredecessorTerm,
        predecessor_recipe,
        predecessor_source,
    )

    p7 = predecessor_source(3, 2, k=1)
    p21 = predecessor_source(5, 1, k=1)
    mixed = predecessor_recipe(
        (PredecessorTerm(p7, 1, False), PredecessorTerm(p21, -1, True))
    )
    assert mixed.denominator == 1 - (1 << 21)
    assert mixed.denominator // p7.denominator == 16513
    mixed.validate()
    with pytest.raises(TypeError, match="checked issuer"):
        PredecessorRecipe()
    object.__setattr__(mixed.terms[0], "sign", -1)
    with pytest.raises(ValueError, match="changed"):
        mixed.validate()
    with pytest.raises(ValueError, match="changed"):
        mersenne_predecessor_quotient(47, mixed)


def test_source_denominator_nonunit_and_whole_modulus() -> None:
    recipe = _recipe(0, (3, 2, False, 1))
    proper = mersenne_predecessor_quotient(21, recipe)
    assert proper is not None and proper.factor == 127
    assert proper.source_kind == "source-denominator"
    assert proper.products == 0 and proper.source_actions == 1
    assert proper.factor * proper.cofactor == (1 << 21) - 1
    assert mersenne_predecessor_quotient(7, recipe) is None
