from fractions import Fraction
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.fields.certified_cf_interval import (
    CFReadoutBudget,
    read_guarded_interval,
)
from number_compiler.sequences.double_reverse.y1_continued_fraction import (
    y1_continued_fraction,
)


def test_y1_prefix_and_guard_refusal() -> None:
    first = y1_continued_fraction(8, 9, budget=CFReadoutBudget(8, 9))
    second = y1_continued_fraction(9, 9, budget=CFReadoutBudget(9, 9))
    assert first.coefficients == (9, 3, 5, 2, 1, 1, 1, 2)
    assert not first.complete
    assert second.coefficients == (*first.coefficients, 39)
    assert second.complete


def test_guards_include_both_endpoints() -> None:
    for lower, upper in ((Fraction(1), Fraction(3, 2)), (Fraction(3, 2), Fraction(2))):
        result = read_guarded_interval(
            lower, upper, CFReadoutBudget(0, 1).reserve(0, 1)
        )
        assert not result.complete
        assert result.coefficients == ()
    with pytest.raises(ValueError, match="ordered"):
        read_guarded_interval(
            Fraction(2), Fraction(1), CFReadoutBudget(0, 1).reserve(0, 1)
        )


def test_budgets_are_checked_before_source() -> None:
    for budget in (CFReadoutBudget(7, 9), CFReadoutBudget(8, 8)):
        with patch(
            "number_compiler.sequences.double_reverse.y1_continued_fraction.isqrt"
        ) as source:
            with pytest.raises(ValueError, match="budget exceeded"):
                y1_continued_fraction(8, 9, budget=budget)
            source.assert_not_called()
        assert (budget.source_digits, budget.coefficients) == (0, 0)
    budget = CFReadoutBudget(8, 9)
    result = y1_continued_fraction(8, 9, budget=budget)
    assert not result.complete
    assert (budget.source_digits, budget.coefficients) == (8, 9)


def test_reservation_cannot_be_reused() -> None:
    demand = CFReadoutBudget(0, 1).reserve(0, 1)
    read_guarded_interval(Fraction(3, 2), Fraction(7, 4), demand)
    with pytest.raises(ValueError, match="unused coefficient reservation"):
        read_guarded_interval(Fraction(3, 2), Fraction(7, 4), demand)
