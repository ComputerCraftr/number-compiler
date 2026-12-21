"""The shipped rational boundary checks source digits and returned values."""

from fractions import Fraction

import pytest

from number_compiler import NumberCompiler
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import rational


@pytest.mark.parametrize("proposal", [(9, 0), (-1, 1), (1, -1), (True, 3), (1, 7)])
def test_repeating_source_rejects_bad_step(
    proposal: tuple[int, int], monkeypatch: pytest.MonkeyPatch
) -> None:
    def invalid_step(*_: object) -> tuple[int, int]:
        return proposal

    monkeypatch.setattr(rational, "_decimal_step_proposal", invalid_step)
    with pytest.raises(ValueError, match="source digit"):
        NumberCompiler(shared_cache=False).nth_rational_double_reverse(
            Fraction(1, 7), 2
        )


def test_pair_checker_refuses_wrong_producer(monkeypatch: pytest.MonkeyPatch) -> None:
    def invalid_pair(*_: object) -> Fraction:
        return Fraction(1)

    monkeypatch.setattr(rational, "_pair_proposal", invalid_pair)
    with pytest.raises(ValueError, match="pair response"):
        NumberCompiler(shared_cache=False).nth_rational_double_reverse(
            Fraction(1, 6), 2
        )


def test_fixed_marker_refuses_invalid_or_noncanonical() -> None:
    for scale in (0, 2, 100, True):
        with pytest.raises(ValueError):
            rational.checked_finite_marker(Fraction(1, 2), scale, 100)
    with pytest.raises(ValueError):
        rational.checked_finite_marker(Fraction(1, 6), 10, 100)
    for invalid in (-1, True, 1.5):
        with pytest.raises(ValueError):
            rational.checked_finite_readout(invalid, 10)  # type: ignore[arg-type]


def test_decimal_nines_are_not_a_canonical_repeating_source() -> None:
    # Fraction normalizes .999... to 1, so it must take the fixed marker branch.
    value = Fraction(9, 9)
    assert rational.finite_radix_scale(value, 100) == 1
    with pytest.raises(AssertionError, match="terminating"):
        rational.repeating_right_carry(value, 100)
    assert NumberCompiler(shared_cache=False).nth_rational_double_reverse(value, 0) == 1


def test_exact_cycle_budget_boundary() -> None:
    assert rational.iterate_repeating(Fraction(1, 7), 2, 24) == Fraction(37, 65)
    with pytest.raises(BudgetExhausted):
        rational.iterate_repeating(Fraction(1, 7), 2, 23)


def test_zero_tick_does_not_allocate_marked_integer() -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_double_reverse(
        Fraction(127, 2), 0, max_state_bits=7
    ) == Fraction(127, 2)
    with pytest.raises(BudgetExhausted):
        compiler.nth_rational_double_reverse(Fraction(127, 2), 2, max_state_bits=7)
