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
