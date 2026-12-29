"""Source-bound, fixed-marker native boundary controls."""

from fractions import Fraction
from types import SimpleNamespace
from unittest.mock import Mock

import pytest

from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.rational_physical_cut import (
    rational_physical_cut,
)


@pytest.mark.parametrize("places", (1, 2))
def test_marked_native_binds_source_and_zero_marker(
    places: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[tuple[int, int, int, int]] = []

    def native(value: int, base: int, multiplier: int, width: int) -> int:
        calls.append((value, base, multiplier, width))
        return 4 if len(calls) == 1 else 8 * 10 ** (places - 1)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE", "1")
    monkeypatch.setattr(
        "number_compiler.kernels.reflected_multiply_module",
        lambda: SimpleNamespace(marked_fixed_step=native),
    )
    result = rational_physical_cut(
        Fraction(2), 10, 2, places, HWorkMeter(10**12), max_state_bits=4096, ticks=2
    )
    assert result.value == Fraction(4, 5)
    assert calls == [(2 * 10**places, 10, 2, places + 1), (4, 10, 2, places)]
    assert (result.source_width, result.first_width) == (1, 0)


def test_marked_native_rejects_wrong_proposal(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE", "1")
    monkeypatch.setattr(
        "number_compiler.kernels.reflected_multiply_module",
        lambda: SimpleNamespace(marked_fixed_step=Mock(return_value=9)),
    )
    with pytest.raises(ValueError, match="differs from checked source"):
        rational_physical_cut(
            Fraction(2), 10, 2, 1, HWorkMeter(10**12), max_state_bits=4096
        )


def test_marked_work_refusal_precedes_native_import(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE", "1")
    monkeypatch.setattr(
        "number_compiler.kernels.reflected_multiply_module",
        lambda: pytest.fail("native imported before work admission"),
    )
    with pytest.raises(BlockContextBudgetExceeded):
        rational_physical_cut(Fraction(2), 10, 2, 1, HWorkMeter(0), max_state_bits=4096)
