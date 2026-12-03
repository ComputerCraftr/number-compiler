"""Exact local output and refusal controls for the bounded quotient."""

from __future__ import annotations

import pytest

from number_compiler.sequences.double_reverse.hermite_band_graph import (
    CONTEXT,
    FIRST_INDEX,
    LAST_INDEX,
    compile_hermite_graph,
    ordered_boundary_observation,
)
from number_compiler.sequences.double_reverse.shared_band_compiler import PERIOD


def test_ordered_boundary_observation_uses_carry_and_parity() -> None:
    digits = bytes((7 * i + 3) % 10 for i in range(CONTEXT))
    growth = (1, 0, 0, 1)
    for phase in range(4):
        actual = ordered_boundary_observation(phase, digits, growth)
        expected = bytearray()
        for j in range(FIRST_INDEX, LAST_INDEX + 1):
            first, second = digits[j - growth[phase] : j + 2 - growth[phase]]
            reflected_left = (digits[j - 1] + 10 * (digits[j] % 2)) // 2
            reflected_right = (digits[j] + 10 * (digits[j + 1] % 2)) // 2
            expected.extend(
                (
                    first,
                    second,
                    second // 5,
                    reflected_left,
                    reflected_right,
                    reflected_left // 5,
                    growth[phase],
                    growth[(phase - 1) % 4],
                )
            )
        assert actual == expected


def test_graph_rejects_incomplete_physical_guard() -> None:
    with pytest.raises(ValueError, match="source guard"):
        compile_hermite_graph(
            bytes(4 * PERIOD),
            (0, 1, 1),
            (bytes(CONTEXT), bytes(CONTEXT)),
            max_states=40000,
            max_edges=400000,
            max_rounds=64,
        )


def test_equal_bounded_output_does_not_authorize_the_next_outer_cut() -> None:
    left = bytearray(CONTEXT)
    right = bytearray(CONTEXT)
    left[28:34] = bytes((5, 8, 3, 8, 0, 6))
    right[28:34] = bytes((5, 8, 3, 8, 2, 6))
    # The admitted observations end at index 29. The next outer pair can
    # distinguish two words even when every issued output agrees.
    assert ordered_boundary_observation(
        0, bytes(left), (0, 0, 1, 1)
    ) == ordered_boundary_observation(0, bytes(right), (0, 0, 1, 1))
    assert (left[31], left[32]) == (8, 0)
    assert (right[31], right[32]) == (8, 2)
