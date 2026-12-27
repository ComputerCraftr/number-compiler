"""The funded radix power shortcut preserves exact cap and source semantics."""

from fractions import Fraction
from unittest.mock import patch

import pytest

from number_compiler.api.xor_real import XorRealValue
from number_compiler.arithmetic.fields import radix_scale as owner
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import radix_window
from number_compiler.sequences.double_reverse.radix_window import (
    RootSeed,
    root_even_band,
)
from number_compiler.sequences.xor_rev8 import fixed_marker_check


@pytest.mark.parametrize("radix", (2, 3, 6, 8, 10, 14, 36, 257))
@pytest.mark.parametrize("power", (0, 1, 2, 3, 8, 17, 32, 58, 64))
def test_radix_scale_preserves_exact_boundaries(radix: int, power: int) -> None:
    value = radix**power
    lower = power * (radix.bit_length() - 1)
    for bits in {
        1,
        max(1, lower),
        max(1, value.bit_length() - 1),
        value.bit_length(),
        value.bit_length() + 1,
        4096,
    }:
        if lower >= bits:
            with pytest.raises(BudgetExhausted, match="radix scale exceeds"):
                owner.radix_scale(radix, power, bits)
        elif value.bit_length() > bits:
            with pytest.raises(BudgetExhausted, match="scaled value exceeds"):
                owner.radix_scale(radix, power, bits)
        else:
            assert owner.radix_scale(radix, power, bits) == value


def test_radix_scale_keeps_near_cap_checked_chain() -> None:
    with patch.object(owner, "scale_product", wraps=owner.scale_product) as product:
        assert owner.radix_scale(6, 58, 4096) == 6**58
        assert product.call_count == 0
        assert owner.radix_scale(6, 3, 8) == 216
        assert product.call_count > 0
        with pytest.raises(BudgetExhausted, match="scaled value exceeds"):
            owner.radix_scale(6, 3, 7)


def test_funded_h_and_xor_queries_use_shared_bounded_power(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", raising=False)
    with (
        patch.object(owner, "scale_product", wraps=owner.scale_product) as product,
        patch.object(radix_window, "radix_scale", wraps=owner.radix_scale) as h_scale,
        patch.object(
            fixed_marker_check, "radix_scale", wraps=owner.radix_scale
        ) as xor_scale,
    ):
        result = root_even_band(
            Fraction(2),
            64,
            -42,
            40,
            max_steps=64,
            max_state_bits=4096,
            max_work=1_000_000,
            radix=6,
            multiplier=2,
        )
        assert len(result) == 40 and result[-10:] == (1,) * 10
        assert any(call.args[:2] == (6, 58) for call in h_scale.call_args_list)
        xor = XorRealValue(RootSeed(2, Fraction(2)), 2).high_support()
        assert xor.integer_component == xor.floor_value == 4
        assert any(call.args[0] == 8 for call in xor_scale.call_args_list)
        assert product.call_count == 0
        before = h_scale.call_count, xor_scale.call_count
        with pytest.raises(BudgetExhausted):
            root_even_band(
                Fraction(2),
                64,
                -42,
                40,
                max_steps=64,
                max_state_bits=4096,
                max_work=1,
                radix=6,
                multiplier=2,
            )
        with pytest.raises(BudgetExhausted):
            XorRealValue(RootSeed(2, Fraction(2)), 2, max_work=1).high_support()
        assert (h_scale.call_count, xor_scale.call_count) == before
