"""Budget the XOR witness validation before scanning its digit fields."""

from fractions import Fraction
from typing import NoReturn

import pytest

from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.xor_rev8 import fixed_marker_check as module


def test_witness_budget_refuses_before_digit_scan(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_digits: tuple[int, ...]) -> NoReturn:
        pytest.fail("unfunded digit scan")

    def exhausted(_units: int) -> NoReturn:
        raise BudgetExhausted("witness budget")

    monkeypatch.setattr(module, "_checked_digit_sequence", forbidden)
    witness = module.FixedMarkerWitness((1,), (1,), (2,), (1,), ((1, 1),), (3,), 0)
    with pytest.raises(BudgetExhausted, match="witness budget"):
        module.check_fixed_marker_witness(
            Fraction(8, 7),
            2,
            0,
            1,
            witness,
            max_state_bits=100,
            max_tail_digits=8,
            charge=exhausted,
        )
