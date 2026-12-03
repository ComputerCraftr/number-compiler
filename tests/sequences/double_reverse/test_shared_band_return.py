"""Local controls for the ordered shared reflected boundary."""

from __future__ import annotations

import pytest

from number_compiler.sequences.double_reverse.parent_relative_rails import (
    relative_cell_with_carry,
)
from number_compiler.sequences.double_reverse.shared_band_compiler import (
    compile_shared_band,
)


def test_shared_two_tick_cell_matches_literal_digit_carries() -> None:
    for a in range(10):
        for b in range(10):
            for c in range(10):
                inner = (2 * b + c // 5) % 10
                preceding = (2 * a + b // 5) % 10
                assert (
                    relative_cell_with_carry(a, b, c // 5)
                    == (2 * inner + preceding // 5) % 10
                )


def test_shared_rails_refuse_a_missing_outer_selector() -> None:
    period = 3456
    # A zero word exercises the two rail clocks, not physical-source admission.
    words = bytes(4 * period)
    selectors = bytearray([2] * period)
    growth = (0, 1, 1, 0)
    for i in range(period):
        if growth[i % 4] == 0:
            selectors[i] = 0
    initial = bytes(44)
    result = compile_shared_band(words + bytes(selectors) + initial, growth)
    assert result == bytes(13 * period)
    selectors[0] = 2
    with pytest.raises(ValueError, match="selector"):
        compile_shared_band(words + bytes(selectors) + initial, growth)
