from __future__ import annotations

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.five_reverse.quotients import (
    MovingCutBudgetExceeded,
    digit_field225,
    digit_field225_signal_word,
    h_power_mod,
    physical_low_band_from_h,
)


def test_settled_digit_field_signal_matches_physical_successors() -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("five-field-signal-test", "workspace")
    arena = LedgerSLPArena(ledger, "five-field-signal-test", "arithmetic")
    try:
        value = 196
        value = 5 * _reverse10(value)
        state = digit_field225(196, 1)
        root = digit_field225_signal_word(arena, scratch, state, 20)
        expected: list[int] = []
        for _ in range(20):
            expected.append((_digit_field(value) % 225) // 25)
            value = 5 * _reverse10(value)
        assert arena.materialize(root) == tuple(expected)
    finally:
        arena.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.entries == ledger.nodes == 0


def _reverse10(value: int) -> int:
    return int(str(value)[::-1])


def _digit_field(value: int) -> int:
    return int("".join(str(5 * int(digit)) for digit in str(value)))


def _h(value: int) -> int:
    parity: int = sum(
        (digit & 1) * 10**index for index, digit in enumerate(_digits(value))
    )
    return (value + 99 * parity) // 2


def _digits(value: int) -> tuple[int, ...]:
    return tuple(int(digit) for digit in str(value)[::-1])


def test_mod225_field_power_matches_independent_physical_recurrence() -> None:
    for seed in range(1, 50):
        value = seed
        for generation in range(9):
            state = digit_field225(seed, generation)
            assert state.residue == _digit_field(value) % 225
            next_value = 5 * _reverse10(value)
            assert (
                state.next_mod1125(leading_source_digit=int(str(value)[0]))
                == _digit_field(next_value) % 1125
            )
            value = next_value


def test_mod225_field_successor_and_power_are_compositional() -> None:
    state = digit_field225(196, 37)
    assert state.successor() == digit_field225(196, 38)
    assert state.power(29) == digit_field225(196, 66)
    assert digit_field225(196, 0).residue == 80
    with pytest.raises(ValueError, match="disagree modulo 25"):
        state.lift_mod1125(51)


def test_late_mod1125_lift_requires_the_physical_leading_port() -> None:
    for seed, trailing_five, expected in (
        (1, True, 925),
        (196, True, 175),
        (205, False, 400),
    ):
        value = seed
        for _ in range(9965):
            value = 5 * _reverse10(value)
        assert (value % 10 == 5) is trailing_five
        value = 5 * _reverse10(value)
        predecessor = digit_field225(seed, 9966)
        if seed != 1:
            assert predecessor.residue == 125
        field = "".join(str(5 * int(digit)) for digit in str(5 * _reverse10(value)))
        # Evaluate the literal decimal word without creating an oversized int.
        exact = 0
        for digit in field:
            exact = (10 * exact + int(digit)) % 1125
        parent = predecessor.successor().residue
        assert exact == expected and exact % 225 == parent
        assert (
            predecessor.next_mod1125(leading_source_digit=int(str(value)[0])) == exact
        )
        if trailing_five:
            assert exact == parent + 225 * ((parent // 25 - 2) % 5)
        else:
            assert parent == 175
            assert exact != parent + 225 * ((parent // 25 - 2) % 5)


def test_h_fixed_precision_power_matches_integer_operator() -> None:
    for source in range(1, 80):
        value = source
        for exponent in range(10):
            for places in range(1, 6):
                assert h_power_mod(source, exponent, places) == value % 10**places
            value = _h(5 * value)


@pytest.mark.parametrize("generation", range(1, 32))
def test_moving_cut_matches_exact_physical_low_band(generation: int) -> None:
    value = 196
    for _ in range(generation):
        value = 5 * _reverse10(value)
    assert physical_low_band_from_h(196, generation, 4) == value % 10_000


def test_moving_cut_refuses_when_precision_budget_is_insufficient() -> None:
    with pytest.raises(MovingCutBudgetExceeded):
        physical_low_band_from_h(196, 511, 4, max_places=8)
