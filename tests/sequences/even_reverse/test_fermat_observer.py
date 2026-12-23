"""Finite checks for the proposed bounded-digit entry observer."""

import pytest

from number_compiler.sequences.even_reverse.core import step
from number_compiler.sequences.even_reverse.fermat_observer import entry_digits


def test_entry_coordinates_match_literal_small_instances() -> None:
    for m in range(2, 9):
        radix = 2 * ((4**m - 1) // 3)
        value = 1
        for tick in range(4 * m + 2):
            if tick >= 2 * m:
                actual = 0
                for digit in entry_digits(m, tick, max_digit_bits=2 * m):
                    assert 0 <= digit < radix
                    actual = radix * actual + digit
                assert actual == value
            value = step(value, radix, 2, max_bits=256)


def test_entry_observer_is_scoped() -> None:
    with pytest.raises(ValueError, match="outside"):
        entry_digits(4, 7, max_digit_bits=8)
