"""Independent integer and rational controls for certified source floors."""

from fractions import Fraction
from math import factorial
from typing import cast

import pytest

from number_compiler.arithmetic.fields.certified_pi import PiOffset, pi_scaled_floor
from number_compiler.arithmetic.fields.certified_real import (
    AffineRoot,
    CertifiedReal,
    EOffset,
    certified_scaled_floor,
    golden_ratio,
    source_bits,
    whole_bound,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted


def _ignore(_amount: int) -> None:
    pass


@pytest.mark.parametrize("radix", [6, 8, 10, 14])
@pytest.mark.parametrize("digits", [0, 1, 8, 24])
def test_affine_root_floor_has_independent_squared_bounds(
    radix: int, digits: int
) -> None:
    source = golden_ratio()
    scale = radix**digits
    result = certified_scaled_floor(source, digits, 4096, _ignore, radix=radix)
    lower = source.d * result - source.a * scale
    upper = source.d * (result + 1) - source.a * scale
    square = source.c * (source.b * scale) ** 2
    assert lower <= 0 or lower**2 <= square
    assert upper > 0 and upper**2 > square


@pytest.mark.parametrize("radix", [6, 8, 10, 14])
@pytest.mark.parametrize("offset", [0, 120])
@pytest.mark.parametrize("digits", [0, 1, 8, 24])
def test_e_floor_matches_independent_factorial_enclosure(
    radix: int, offset: int, digits: int
) -> None:
    n = 80
    partial = sum((Fraction(1, factorial(k)) for k in range(n + 1)), Fraction())
    lower = (partial + offset) * radix**digits
    upper = (partial + offset + Fraction(1, n * factorial(n))) * radix**digits
    expected = lower.numerator // lower.denominator
    assert upper.numerator // upper.denominator == expected
    assert (
        certified_scaled_floor(EOffset(offset), digits, 4096, _ignore, radix=radix)
        == expected
    )


def test_certified_sources_keep_owners_bounds_and_pi_floor() -> None:
    phi, pi, e = golden_ratio(), PiOffset(120), EOffset(120)
    assert all(isinstance(source, CertifiedReal) for source in (phi, pi, e))
    assert (whole_bound(phi), whole_bound(pi), whole_bound(e)) == (2, 124, 123)
    assert source_bits(phi) == 3 and source_bits(pi) == source_bits(e) == 7
    assert certified_scaled_floor(pi, 8, 4096, _ignore) == pi_scaled_floor(
        pi, 8, 4096, _ignore
    )
    assert certified_scaled_floor(AffineRoot(3, 2, 7, 5), 0, 4096, _ignore) == 1
    with pytest.raises(ValueError, match="exact rational"):
        AffineRoot(1, 1, 4, 2)
    with pytest.raises(TypeError):
        EOffset(cast(int, True))
    with pytest.raises(ValueError):
        AffineRoot(0, 0, 5, 2)


def test_certified_source_checks_state_and_propagates_work_refusal() -> None:
    with pytest.raises(BudgetExhausted):
        certified_scaled_floor(EOffset(120), 1, 6, _ignore)
    with pytest.raises(BudgetExhausted):
        certified_scaled_floor(golden_ratio(), 20, 32, _ignore)
    seen: list[int] = []

    def refuse(amount: int) -> None:
        seen.append(amount)
        raise BudgetExhausted("work refused")

    with pytest.raises(BudgetExhausted, match="work refused"):
        certified_scaled_floor(EOffset(), 2, 4096, refuse)
    assert len(seen) == 1 and seen[0] > 0


@pytest.mark.parametrize(
    ("radix", "digits", "other_radix", "other_digits", "expected", "other_expected"),
    (
        (10, 1, 8, 1, 31, 25),
        (10, 4, 6, 5, 31415, 24429),
        (10, 11, 14, 9, 314159265358, 64908592792),
    ),
)
def test_pi_floor_cache_rejects_cross_radix_precision_aliases(
    radix: int,
    digits: int,
    other_radix: int,
    other_digits: int,
    expected: int,
    other_expected: int,
) -> None:
    from number_compiler.arithmetic.fields.certified_floor_cache import PiFloorCheck

    source = PiOffset(0)
    costs: list[int] = []
    owner = PiFloorCheck(source, 4096, radix=radix)
    first = owner.read(source, digits, 4096, costs.append, radix=radix)
    assert first == expected
    original_cost = sum(costs)
    costs.clear()
    with pytest.raises(ValueError, match="binding changed"):
        owner.read(source, other_digits, 4096, costs.append, radix=other_radix)
    assert costs == []
    other = PiFloorCheck(source, 4096, radix=other_radix)
    actual = other.read(source, other_digits, 4096, costs.append, radix=other_radix)
    assert actual == other_expected
    naive_projection = first * other_radix**other_digits // radix**digits
    assert naive_projection == other_expected - 1
    replay: list[int] = []
    assert owner.read(source, digits, 4096, replay.append, radix=radix) == first
    assert replay == [original_cost]


def test_pi_floor_cache_rejects_producer_identity_and_budget_changes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields import certified_real
    from number_compiler.arithmetic.fields.certified_floor_cache import PiFloorCheck

    source = PiOffset(120)
    owner = PiFloorCheck(source, 4096, radix=10)
    charges: list[int] = []
    result = owner.read(source, 4, 4096, charges.append, radix=10)
    total = sum(charges)
    assert total > 0

    def refuse(amount: int) -> None:
        if amount > total - 1:
            raise BudgetExhausted("cache work refused")

    with pytest.raises(BudgetExhausted, match="cache work refused"):
        owner.read(source, 4, 4096, refuse, radix=10)
    assert owner.read(source, 4, 4096, _ignore, radix=10) == result
    with pytest.raises(ValueError, match="binding changed"):
        owner.read(source, 4, 4095, _ignore, radix=10)
    monkeypatch.setattr(certified_real, "pi_scaled_floor", certified_scaled_floor)
    with pytest.raises(ValueError, match="binding changed"):
        owner.read(source, 4, 4096, _ignore, radix=10)


@pytest.mark.parametrize("denominator", (5, 239))
@pytest.mark.parametrize("scale", (1, 5, 25, 100, 125, 10**25, 14**25))
def test_pi_signed_round_counts_match_literal_term_bounds(
    denominator: int, scale: int
) -> None:
    from number_compiler.arithmetic.fields.certified_pi import atan_scaled_bounds

    terms = [
        (index, denominator ** (2 * index + 1))
        for index in range(scale.bit_length() + 1)
        if (2 * index + 1) * denominator ** (2 * index + 1) <= scale
    ]
    fractions = [Fraction(scale, (2 * index + 1) * power) for index, power in terms]
    lower = (
        sum(
            (term.numerator // term.denominator)
            if index % 2 == 0
            else (-term.numerator) // term.denominator
            for index, term in enumerate(fractions)
        )
        - len(terms) % 2
    )
    upper = sum(
        -(-term.numerator // term.denominator)
        if index % 2 == 0
        else -(term.numerator // term.denominator)
        for index, term in enumerate(fractions)
    ) + int(len(terms) % 2 == 0)
    expected_charges = [
        scale.bit_length() + power.bit_length() + 1 for _, power in terms
    ]
    charged: list[int] = []
    assert atan_scaled_bounds(denominator, scale, charged.append) == (lower, upper)
    assert charged == expected_charges
    for stop in range(len(expected_charges)):
        observed: list[int] = []

        def refuse(
            amount: int, entries: list[int] = observed, limit: int = stop
        ) -> None:
            entries.append(amount)
            if len(entries) == limit + 1:
                raise BudgetExhausted("term refused")

        with pytest.raises(BudgetExhausted, match="term refused"):
            atan_scaled_bounds(denominator, scale, refuse)
        assert observed == expected_charges[: stop + 1]
