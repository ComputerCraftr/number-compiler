"""Exact API behavior and independent physical-step controls."""

import pytest

from number_compiler.api.even_reverse import EvenReverseQuery
from number_compiler.resources.budget_exhausted import BudgetExhausted


@pytest.mark.parametrize(
    ("radix", "multiplier", "expected"), [(6, 2, 2), (6, 3, 3), (14, 2, 2)]
)
def test_public_query(radix: int, multiplier: int, expected: int) -> None:
    assert EvenReverseQuery(1, 1, radix, multiplier).value() == expected


def test_public_query_validates_zero_tick() -> None:
    with pytest.raises(ValueError):
        EvenReverseQuery(1, 0, 6, 4)
    with pytest.raises(TypeError):
        EvenReverseQuery(True, 0, 6, 3)


def test_public_query_budget() -> None:
    with pytest.raises(BudgetExhausted):
        EvenReverseQuery(1, 2, 6, 3, max_steps=1).value()
    with pytest.raises(BudgetExhausted):
        EvenReverseQuery(1, 1, 6, 3, max_bits=1).value()
