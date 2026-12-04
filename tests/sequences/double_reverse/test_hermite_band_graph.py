"""Exact local output and refusal controls for the bounded quotient."""

from __future__ import annotations

import pytest

from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture
from number_compiler.sequences.double_reverse.hermite_band_graph import (
    CONTEXT,
    FIRST_INDEX,
    LAST_INDEX,
    _two_tick_packed,
    compile_hermite_graph,
    ordered_boundary_observation,
)
from number_compiler.sequences.double_reverse.shared_band_compiler import PERIOD


@pytest.mark.parametrize("width", (3, 5, 22, 32, 33, 46, 48))
@pytest.mark.parametrize("quiet", (0, 1))
def test_packed_sweeps_match_every_physical_exterior(width: int, quiet: int) -> None:
    source = bytes((7 * i + 3) % 10 for i in range(width))
    units = ((1 << (8 * (width + 1))) - 1) // 255
    for exterior in range(10):
        physical = source + bytes((exterior,))
        packed = _two_tick_packed(
            int.from_bytes(physical, "little"), units, width, quiet
        )
        assert packed == two_tick_aperture(physical, quiet, width)
        representative = (0, 5)[exterior // 5]
        assert packed == two_tick_aperture(
            source + bytes((representative,)), quiet, width
        )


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
