"""Exact multi-pair zero windows retain their native source and extent."""

from fractions import Fraction
from types import SimpleNamespace
from typing import cast

import pytest

from number_compiler import kernels
from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import open_h_pair
from number_compiler.sequences.double_reverse.radix_window import root_even_band


@pytest.mark.requires_native
@pytest.mark.parametrize("radix,multiplier", [(10, 5), (10, 2), (6, 2), (14, 2)])
def test_native_zero_window_retains_source_extent_and_work(
    radix: int, multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    module = kernels.reflected_multiply_module()
    assert module is not None
    kernel = getattr(module, "checked_radix_window", None)
    assert callable(kernel)
    packets: list[tuple[object, ...]] = []

    def counted(*args: object) -> object:
        result: object = kernel(*args)
        assert type(result) is tuple
        fields = cast(tuple[object, ...], result)
        packets.append(fields)
        return fields

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(checked_radix_window=counted),
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    result = root_even_band(
        Fraction(2),
        64,
        -100,
        32,
        max_steps=64,
        max_state_bits=4096,
        max_work=200_000,
        radix=radix,
        multiplier=multiplier,
    )
    assert result == (0,) * 32 and len(packets) == 1
    source, quotient, output, divisions, chunks, pairs, _transfers = packets[0]
    assert source == bytes(96) and quotient == 0 and output == bytes(32)
    assert (divisions, chunks, pairs) == (96, 576, 0)
    full: object = kernel(0, radix, multiplier, 96, 32, False)
    assert type(full) is tuple
    full_fields = cast(tuple[object, ...], full)
    assert full_fields[:5] == packets[0][:5] and full_fields[5] == 1008
    packets.clear()
    with pytest.raises(BudgetExhausted):
        root_even_band(
            Fraction(2),
            64,
            -100,
            32,
            max_steps=64,
            max_state_bits=4096,
            max_work=1,
            radix=radix,
            multiplier=multiplier,
        )
    assert not packets

    # A single nonzero digit must use the ordinary ordered action.
    packet: object = kernel(1, radix, multiplier, 96, 32, True)
    assert type(packet) is tuple
    fields = cast(tuple[object, ...], packet)
    source, quotient, output, divisions, chunks, _pairs, _transfers = fields
    assert type(source) is bytes and quotient == 0 and source[-1] == 1
    assert output == bytes(
        OrderedRadixResponse(radix, multiplier).open_window_steps(
            source, 32, max_work=32 * 63
        )
    )
    assert (divisions, chunks) == (96, 576)
    with pytest.raises(ValueError):
        kernel(0, radix, multiplier, 64, 32, True)
