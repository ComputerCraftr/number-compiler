"""Authenticated periodic continuation of an exact fixed-marker source."""

from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction
from typing import cast

import pytest

from number_compiler.api.xor_real import XorRealValue
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.xor_rev8 import periodic_source
from number_compiler.sequences.xor_rev8.fixed_marker_band import (
    FixedMarkerBand,
    fixed_marker_band,
)


@pytest.mark.parametrize(
    "source,multiplier,expected",
    (
        (Fraction(1, 7), 2, Fraction(5, 7)),
        (Fraction(1, 7), 3, Fraction(52, 7)),
        (Fraction(8, 7), 2, Fraction(40, 7)),
        (Fraction(862, 7), 2, Fraction(1944, 7)),
        (Fraction(1, 3), 2, Fraction(5, 4)),
        (Fraction(2, 3), 2, Fraction(0)),
    ),
)
def test_periodic_next_matches_exact_result_and_checked_band(
    source: Fraction,
    multiplier: int,
    expected: Fraction,
) -> None:
    value = XorRealValue(source, multiplier)
    actual = value.next_rational()
    assert actual == expected
    _check_fractional_band(value, actual, 24)


def _check_fractional_band(value: XorRealValue, actual: Fraction, count: int) -> None:
    support = value.high_support()
    fraction = actual - support.integer_component
    assert 0 <= fraction <= 1
    digits: list[int] = []
    if fraction == 1:
        digits = [7] * count
    else:
        for _ in range(count):
            digit, remainder = divmod(8 * fraction.numerator, fraction.denominator)
            digits.append(digit)
            fraction = Fraction(remainder, fraction.denominator)
    assert value.band(-count, count).digits == tuple(reversed(digits))


def test_periodic_output_endpoint_normalization() -> None:
    assert periodic_source.periodic_value((7, 7), 0) == 1
    assert periodic_source.periodic_value((0,), 0) == 0
    assert periodic_source.periodic_value((3, 7), 1) == Fraction(1, 2)
    with pytest.raises(ValueError, match="invalid periodic"):
        periodic_source.periodic_value((8,), 0)


def test_periodic_next_rejects_ambiguous_tail_and_tight_budgets() -> None:
    with pytest.raises(ValueError, match="two-sided phase|ambiguous"):
        XorRealValue(Fraction(1, 3), 3).next_rational()
    with pytest.raises(BudgetExhausted):
        XorRealValue(Fraction(1, 7), 2, max_work=1).next_rational()
    with pytest.raises(BudgetExhausted):
        XorRealValue(Fraction(1, 7), 2, max_state_bits=4).next_rational()
    with pytest.raises(TypeError, match="rational source"):
        XorRealValue(PiOffset(1), 2).next_rational()


def test_periodic_next_rejects_changed_finite_witness(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    incumbent = cast(Callable[..., FixedMarkerBand], fixed_marker_band)

    def tamper(*args: object, **kwargs: object) -> FixedMarkerBand:
        answer = incumbent(*args, **kwargs)
        return replace(answer, digits=(answer.digits[0] ^ 1,) + answer.digits[1:])

    monkeypatch.setattr(periodic_source, "fixed_marker_band", tamper)
    with pytest.raises(ValueError, match="witness differs"):
        XorRealValue(Fraction(1, 7), 2).next_rational()


def test_periodic_next_small_sources_match_independent_windows() -> None:
    for denominator in range(2, 13):
        for numerator in range(1, denominator):
            source = Fraction(numerator, denominator)
            for multiplier in (2, 3):
                value = XorRealValue(source, multiplier)
                try:
                    result = value.next_rational()
                except ValueError as error:
                    assert "two-sided phase" in str(error) or "ambiguous" in str(error)
                    continue
                _check_fractional_band(value, result, 16)


def test_periodic_next_work_boundary_is_enforced() -> None:
    low, high = 1, 1_000_000
    while high - low > 1:
        middle = (low + high) // 2
        try:
            XorRealValue(Fraction(1, 7), 2, max_work=middle).next_rational()
        except BudgetExhausted:
            low = middle
        else:
            high = middle
    assert XorRealValue(Fraction(1, 7), 2, max_work=high).next_rational() == Fraction(
        5, 7
    )
    with pytest.raises(BudgetExhausted):
        XorRealValue(Fraction(1, 7), 2, max_work=high - 1).next_rational()


def test_composed_periodic_source_preserves_marker_and_limits() -> None:
    value = XorRealValue(Fraction(1, 7), 2, max_steps=4)
    assert value.advance_rational(1) == Fraction(5, 7)
    assert value.advance_rational(2) == Fraction(5, 28)
    _check_fractional_band(value, Fraction(5, 7), 24)
    _check_fractional_band(XorRealValue(Fraction(5, 7), 2), Fraction(5, 28), 24)
    assert XorRealValue(Fraction(4, 7), 2, max_steps=4).advance_rational(2) == Fraction(
        5, 7
    )
    with pytest.raises(ValueError, match="changed the fixed marker"):
        XorRealValue(Fraction(1, 7), 3, max_steps=4).advance_rational(2)
    with pytest.raises(ValueError, match="integer endpoint"):
        XorRealValue(Fraction(2, 3), 2, max_steps=4).advance_rational(2)
    with pytest.raises(ValueError, match="two-sided phase|ambiguous"):
        XorRealValue(Fraction(1, 3), 3, max_steps=4).advance_rational(2)
    with pytest.raises(BudgetExhausted):
        XorRealValue(Fraction(1, 7), 2, max_steps=4, max_work=1).advance_rational(2)
    with pytest.raises(ValueError):
        XorRealValue(Fraction(1, 7), 2, max_steps=2).advance_rational(2)
    with pytest.raises(BudgetExhausted, match="marker exceeds state"):
        XorRealValue(Fraction(1, 7), 2, max_state_bits=5).advance_rational(2)


def test_periodic_composition_retains_exact_return_and_charges_work(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[Fraction] = []
    incumbent = XorRealValue.next_rational

    def count(source: XorRealValue) -> Fraction:
        assert type(source.source) is Fraction
        calls.append(source.source)
        return incumbent(source)

    monkeypatch.setattr(XorRealValue, "next_rational", count)
    value = XorRealValue(Fraction(1, 2), 2, max_steps=120, max_work=1_036_200)
    assert value.advance_rational(60) == Fraction(5, 32)
    assert calls == [
        Fraction(1, 2),
        Fraction(17, 32),
        Fraction(5, 8),
        Fraction(5, 32),
        Fraction(17, 32),
        Fraction(5, 8),
    ]
    with pytest.raises(BudgetExhausted, match="fixed-marker source exceeds work"):
        XorRealValue(
            Fraction(1, 2), 2, max_steps=120, max_work=1_036_199
        ).advance_rational(60)
