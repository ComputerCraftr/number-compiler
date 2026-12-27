"""A second selected step uses the checked first endpoint as its source."""

from collections.abc import Callable
from fractions import Fraction
from types import SimpleNamespace
from typing import cast

import pytest

from number_compiler import kernels
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import rational
from tests.support.backward_radix import proposal


@pytest.mark.parametrize(
    ("source", "base"),
    (
        (Fraction(1, 7), 10),
        (Fraction(1, 13), 10),
        (Fraction(1, 11), 10),
        (Fraction(1, 5), 6),
        (Fraction(1, 11), 8),
        (Fraction(1, 9), 14),
    ),
)
def test_two_tick_window_and_finite_transition(
    source: Fraction, base: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    endpoint = compiler.nth_rational_reverse_add(source, 2, base)
    expected = rational.rational_window(endpoint, base, 1, 8)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=proposal),
    )
    assert (
        compiler.rational_reverse_band(source, 2, 1, 8, FamilyId.REVERSE_ADD, base=base)
        == expected
    )


def test_two_tick_work_and_budget_refusal(monkeypatch: pytest.MonkeyPatch) -> None:
    calls: list[tuple[int, int, int]] = []
    forward: list[int] = []
    incumbent = cast(
        Callable[[int, int, int], tuple[int, int]], vars(rational)["_next"]
    )

    def next_digit(remainder: int, denominator: int, radix: int) -> tuple[int, int]:
        forward.append(1)
        return incumbent(remainder, denominator, radix)

    def action(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        calls.append((q, start, count))
        return proposal(a, q, radix, start, count)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=action),
    )
    monkeypatch.setattr(rational, "_next", next_digit)
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.rational_reverse_band(
        Fraction(1, 13), 2, 1, 8, FamilyId.REVERSE_ADD
    ) == (8, 0, 2, 1, 9, 7, 8, 0)
    assert calls == [(13, 0, 6), (91, 0, 16)]
    assert len(forward) == 6
    calls.clear()
    forward.clear()
    with pytest.raises(BudgetExhausted, match="radix period"):
        compiler.rational_reverse_band(
            Fraction(1, 13), 2, 1, 8, FamilyId.REVERSE_ADD, max_state_bits=7
        )
    assert calls == []
    assert len(forward) == 1
    forward.clear()
    with pytest.raises(BudgetExhausted, match="tick exceeds"):
        compiler.rational_reverse_band(
            Fraction(1, 13), 2, 1, 8, FamilyId.REVERSE_ADD, max_steps=1
        )
    assert calls == [] and forward == []


def test_two_tick_unresolved_carry_uses_scalar_final_step(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []

    def action(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        calls.append(count)
        return proposal(a, q, radix, start, count)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=action),
    )
    compiler = NumberCompiler(shared_cache=False)
    expected = rational.rational_window(Fraction(163, 91), 10, 1, 1)
    assert (
        compiler.rational_reverse_band(Fraction(1, 7), 2, 1, 1, FamilyId.REVERSE_ADD)
        == expected
    )
    assert calls == [6, 2]
