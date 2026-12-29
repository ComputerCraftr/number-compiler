"""Transient, inverse phase and acquisition bounds for finite rational cuts."""

from fractions import Fraction
from math import gcd

import pytest

from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields import radix_factors
from number_compiler.arithmetic.fields import rational_physical_cut as physical
from number_compiler.arithmetic.fields.certified_cf_interval import (
    CFReadoutBudget,
    read_source_interval,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted


def test_tail_phase_must_return_to_the_reduced_remainder(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # 1/14 = 0.0(714285)... has one transient position, then denominator 7.
    calls: list[tuple[int, int, int]] = []

    def wrong_inverse(base: int, exponent: int, modulus: int) -> int:
        calls.append((base, exponent, modulus))
        return 0

    monkeypatch.setattr(physical, "pow", wrong_inverse, raising=False)
    source = physical.RationalPhysicalCFSource(Fraction(1, 14), 10, 2, 4, 4096, 10**9)
    with pytest.raises(ValueError, match="tail phase"):
        source.bracket(4)
    assert calls == [(10, -3, 7)]
    assert source.issued is None


@pytest.mark.parametrize(
    ("source", "cut", "value", "first_width", "preperiod", "tail"),
    (
        (Fraction(1, 6), 3, Fraction(2231, 500), 1, 1, 3),
        (Fraction(1, 8), 3, Fraction(2401, 500), 1, 3, 1),
        (Fraction(1, 8), 4, Fraction(2401, 5000), 0, 3, 1),
        (Fraction(0), 3, Fraction(0), 0, 0, 1),
        (Fraction(1, 8), 1, Fraction(2, 5), 0, 3, 1),
    ),
)
def test_finite_source_markers(
    source: Fraction,
    cut: int,
    value: Fraction,
    first_width: int,
    preperiod: int,
    tail: int,
) -> None:
    meter = HWorkMeter(10**9)
    result = physical.rational_physical_cut(
        source, 10, 2, cut, meter, max_state_bits=4096
    )
    assert (result.value, result.source_width, result.first_width) == (
        value,
        0,
        first_width,
    )
    assert (result.preperiod, result.tail_denominator) == (preperiod, tail)
    assert result.work_used == meter.used > 0


def test_zero_coefficient_demand_uses_no_issuer_or_source_digits() -> None:
    source = physical.RationalPhysicalCFSource(Fraction(1, 6), 10, 2, 3, 1, 0)
    budget = CFReadoutBudget(0, 0)
    result = read_source_interval(source, 3, 0, budget=budget)
    assert result.complete and not result.coefficients
    assert source.issued is None and budget.source_digits == budget.coefficients == 0
    with pytest.raises(ValueError, match="differs from source demand"):
        source.bracket(0)


@pytest.mark.parametrize("state", (True, False))
def test_budget_refusal_precedes_denominator_split(
    monkeypatch: pytest.MonkeyPatch, state: bool
) -> None:
    calls: list[tuple[int, int]] = []
    split = radix_factors.radix_factors

    def observed_split(denominator: int, radix: int) -> tuple[int, int]:
        calls.append((denominator, radix))
        return split(denominator, radix)

    monkeypatch.setattr(radix_factors, "radix_factors", observed_split)
    meter = HWorkMeter(10**9 if state else 0)
    with pytest.raises(BudgetExhausted if state else BlockContextBudgetExceeded):
        physical.rational_physical_cut(
            Fraction(1, 6), 10, 2, 3, meter, max_state_bits=1 if state else 4096
        )
    assert meter.used == 0 and calls == []

    # Prove that the probe observes the real issuer on a funded request.
    result = physical.rational_physical_cut(
        Fraction(1, 6), 10, 2, 3, HWorkMeter(10**9), max_state_bits=4096
    )
    assert calls == [(6, 10)]
    assert (result.preperiod, result.tail_denominator) == (1, 3)


def test_marked_exact_reverse_admits_fitting_state_and_refuses_next(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE", raising=False)
    meter = HWorkMeter(10**15)
    result = physical.rational_physical_cut(
        Fraction(1), 3, 2, 1, meter, max_state_bits=64, ticks=41
    )
    assert result.value == Fraction(7_794_476_239_686_627_200, 3)
    assert result.value.numerator.bit_length() == 63
    assert result.work_used == meter.used > 0
    exhausted = HWorkMeter(10**15)
    with pytest.raises(BudgetExhausted, match="marked reversal"):
        physical.rational_physical_cut(
            Fraction(1), 3, 2, 1, exhausted, max_state_bits=64, ticks=42
        )
    assert exhausted.used > meter.used


def test_marked_reversed_intermediate_is_bounded_before_product() -> None:
    from number_compiler.arithmetic.fields.radix_scale import marked_action

    # The source 12 fits four bits but its two-digit reversal 21 does not.
    with pytest.raises(BudgetExhausted, match="radix value"):
        marked_action(12, 10, 2, 1, 4, 1, lambda _amount: None)


@pytest.mark.parametrize(
    ("radix", "multiplier"),
    [
        (radix, multiplier)
        for radix in range(3, 17)
        for multiplier in range(2, radix)
        if gcd(radix, multiplier) == 1
    ],
)
def test_marked_exact_boundary_for_each_coprime_geometry(
    radix: int, multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.arithmetic.fields.radix_scale import marked_action

    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE", raising=False)
    # The fixed three-digit word 101 is its own reversal in every radix.
    source = radix**2 + 1
    expected = multiplier * source
    bits = expected.bit_length()
    value, scale, source_width, _, _ = marked_action(
        source, radix, multiplier, 1, bits, 1, lambda _amount: None
    )
    assert (value, scale, source_width) == (expected, radix, 2)
    with pytest.raises(BudgetExhausted):
        marked_action(source, radix, multiplier, 1, bits - 1, 1, lambda _amount: None)
