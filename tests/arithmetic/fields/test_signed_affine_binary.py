"""Signed binary bands use exact source and rounding authority."""

from fractions import Fraction
from math import isqrt

import pytest

from number_compiler.arithmetic.fields.certified_real import (
    AffineRoot,
    golden_ratio,
    signed_affine_binary_band,
    validate_signed_affine_binary,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted


@pytest.mark.parametrize("action", ((1, 0), (-1, 4), (3, 0), (2, -1)))
@pytest.mark.parametrize("start,count", ((-4, 12), (-2, 3), (0, 16), (100, 16)))
def test_fraction_bands_and_exact_negative_rounding(
    action: tuple[int, int], start: int, count: int
) -> None:
    source = Fraction(3, 2)
    coefficient, offset = action
    value = coefficient * source + offset
    places = max(0, start + count - 1)
    scaled = value.numerator * (1 << places) // value.denominator
    expected = tuple((scaled >> (places - p)) & 1 for p in range(start, start + count))
    validate_signed_affine_binary(
        source, coefficient, offset, start, count, max_state_bits=1024, max_work=100_000
    )
    assert (
        signed_affine_binary_band(
            source,
            coefficient,
            offset,
            start,
            count,
            max_state_bits=1024,
            max_work=100_000,
        )
        == expected
    )
    assert (
        signed_affine_binary_band(
            Fraction(9, 4),
            coefficient,
            offset,
            start,
            count,
            quadratic_radicand=True,
            max_state_bits=1024,
            max_work=100_000,
        )
        == expected
    )


@pytest.mark.parametrize("action", ((1, 0), (-1, 4), (3, 0), (2, -1)))
def test_irrational_sqrt_and_phi_bands(action: tuple[int, int]) -> None:
    coefficient, offset = action
    start, count = -2, 66
    places = start + count - 1
    scale = 1 << places
    for source, radicand, divisor, shift in (
        (Fraction(2), 2, 1, 0),
        (golden_ratio(), 5, 2, 1),
    ):
        scaled = abs(coefficient) * scale
        floor = (shift * scaled + isqrt(radicand * scaled * scaled)) // divisor
        value = (floor if coefficient > 0 else -floor - 1) + offset * scale
        expected = tuple(
            (value >> (places - p)) & 1 for p in range(start, start + count)
        )
        assert (
            signed_affine_binary_band(
                source,
                coefficient,
                offset,
                start,
                count,
                quadratic_radicand=isinstance(source, Fraction),
                max_state_bits=1024,
                max_work=100_000,
            )
            == expected
        )


@pytest.mark.parametrize(
    "source,quadratic",
    (
        (Fraction(1), False),
        (Fraction(2), False),
        (Fraction(4), True),
        (AffineRoot(3, 1, 2, 1), False),
    ),
)
def test_outside_source_guard_rejected(
    source: Fraction | AffineRoot, quadratic: bool
) -> None:
    with pytest.raises(ValueError, match="1 < x < 2"):
        validate_signed_affine_binary(
            source,
            1,
            0,
            0,
            8,
            max_state_bits=1024,
            max_work=100_000,
            quadratic_radicand=quadratic,
        )
    with pytest.raises(ValueError, match="1 < x < 2"):
        signed_affine_binary_band(
            source,
            1,
            0,
            0,
            8,
            max_state_bits=1024,
            max_work=100_000,
            quadratic_radicand=quadratic,
        )


def test_preflight_refuses_state_work_and_invalid_action() -> None:
    for function in (validate_signed_affine_binary, signed_affine_binary_band):
        with pytest.raises(BudgetExhausted, match="state-bits"):
            function(Fraction(3, 2), 1, 0, 100, 8, max_state_bits=32, max_work=100_000)
        with pytest.raises(BudgetExhausted, match="work limit"):
            function(Fraction(3, 2), 1, 0, 0, 8, max_state_bits=1024, max_work=1)
        with pytest.raises(ValueError, match="unsupported"):
            function(Fraction(3, 2), 4, 0, 0, 8, max_state_bits=1024, max_work=100_000)
