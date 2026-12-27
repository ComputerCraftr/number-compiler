"""Finite carry masks preserve both ordered rails and the birth shift."""

from itertools import product

import pytest

from number_compiler.arithmetic.carry.finite_pair_transfer import (
    UnresolvedPairWindow,
    finite_pair_digit,
    finite_pair_layer,
    ordered_pair_digits,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.formula.skew_residue_laws import (
    pair_growth_interior,
    pair_no_growth,
)


@pytest.mark.parametrize("radix", (2, 3, 4, 10))
def test_ordered_digits_match_pair_algebra(radix: int) -> None:
    for previous, current, left, right, birth in product(
        range(2 * radix - 1), range(2 * radix - 1), range(2), range(2), range(2)
    ):
        low, high = ordered_pair_digits(previous, current, birth, left, right, radix)
        high_symbol = previous if birth else current
        low_out = (current + left) // radix
        high_out = (high_symbol + right) // radix
        expected = (
            pair_growth_interior(
                current, previous, left, low_out, right, high_out, radix
            )
            if birth
            else pair_no_growth(current, left, low_out, right, high_out, radix)
        )
        assert low + high == expected


@pytest.mark.parametrize("radix", (2, 3, 4, 10))
@pytest.mark.parametrize("birth", (0, 1))
def test_finite_layer_contains_literal_rails(radix: int, birth: int) -> None:
    admitted = 0
    for symbols in product((0, radix - 1, 2 * radix - 2), repeat=5):
        cells = [1 << x for x in symbols]
        try:
            masks, ordered = finite_pair_layer(
                cells, radix, birth, 2, 3, ordered=True, max_work=100_000_000
            )
        except UnresolvedPairWindow:
            continue
        admitted += 1
        assert type(masks) is list and len(masks) == 3 and len(ordered) == 1
        for inlet_left, inlet_right in product(range(2), repeat=2):
            left = [0] * 5
            right = [0] * 5
            carry = inlet_left
            for i, symbol in enumerate(symbols):
                left[i] = carry
                carry = (symbol + carry) // radix
            carry = inlet_right
            for i in range(4, -1, -1):
                right[i] = carry
                carry = (symbols[i] + carry) // radix
            for i in range(1, 4):
                high_inlet = (symbols[i] + right[i]) // radix if birth else right[i]
                pair = ordered_pair_digits(
                    symbols[i - 1], symbols[i], birth, left[i], high_inlet, radix
                )
                assert masks[i - 1] & (1 << sum(pair))
                if i == 2:
                    assert ordered == (pair,)
    assert admitted > 0
    with pytest.raises(UnresolvedPairWindow, match="non-singleton"):
        finite_pair_layer(
            [1 << (radix - 1)] * 5,
            radix,
            birth,
            2,
            3,
            ordered=True,
            max_work=100_000_000,
        )


def test_birth_uses_previous_high_digit() -> None:
    assert ordered_pair_digits(1, 7, 1, 0, 0, 10) == (7, 1)
    assert ordered_pair_digits(1, 7, 0, 0, 0, 10) == (7, 7)


def test_work_cap_scales_with_radix_and_precedes_transfer() -> None:
    cells = [1] * 5
    with pytest.raises(BlockContextBudgetExceeded):
        finite_pair_layer(cells, 10, 0, 2, 3, ordered=True, max_work=5 * 8 * 19**2 - 1)
    result, ordered = finite_pair_layer(
        cells, 10, 0, 2, 3, ordered=True, max_work=5 * 8 * 19**2
    )
    assert result == [1, 1, 1] and ordered == ((0, 0),)
    with pytest.raises(ValueError, match="invalid finite pair masks"):
        finite_pair_layer(
            [1, 1, 1 << 19, 1, 1], 10, 0, 2, 3, ordered=True, max_work=100_000
        )


@pytest.mark.parametrize("radix", (2, 3, 4, 10))
def test_finite_digit_requires_singleton_carry_and_work(radix: int) -> None:
    cells = [1, 1, 1 << (radix - 1)]
    work = 8 * len(cells) * (2 * radix - 1) ** 2
    assert finite_pair_digit(cells, radix, 2, max_work=work) == radix - 1
    with pytest.raises(BlockContextBudgetExceeded):
        finite_pair_digit(cells, radix, 2, max_work=work - 1)
    with pytest.raises(UnresolvedPairWindow):
        finite_pair_digit([1 << (radix - 1)] * 3, radix, 2, max_work=work)
