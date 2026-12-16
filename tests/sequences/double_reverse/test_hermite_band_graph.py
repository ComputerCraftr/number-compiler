"""Exact local output and refusal controls for the bounded quotient."""

from __future__ import annotations

from itertools import product

import pytest

from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture
from number_compiler.sequences.double_reverse.hermite_band_graph import (
    CONTEXT,
    FIRST_INDEX,
    LAST_INDEX,
    compile_hermite_graph,
    ordered_boundary_observation,
    packed_two_tick_aperture,
)
from number_compiler.sequences.double_reverse.shared_band_compiler import PERIOD


@pytest.mark.parametrize("width", (3, 5, 22, 32, 33, 46, 48))
@pytest.mark.parametrize("quiet", (0, 1))
def test_packed_sweeps_match_every_physical_exterior(width: int, quiet: int) -> None:
    source = bytes((7 * i + 3) % 10 for i in range(width))
    units = ((1 << (8 * (width + 1))) - 1) // 255
    for exterior in range(10):
        physical = source + bytes((exterior,))
        packed = packed_two_tick_aperture(
            int.from_bytes(physical, "little"), units, width, quiet
        )
        assert packed == two_tick_aperture(physical, quiet, width)
        representative = (0, 5)[exterior // 5]
        assert packed == two_tick_aperture(
            source + bytes((representative,)), quiet, width
        )


def test_all_three_digit_carry_and_exterior_combinations() -> None:
    units = ((1 << 32) - 1) // 255
    for digits in product(range(10), repeat=3):
        prefix = bytes(digits)
        for exterior in range(10):
            source = prefix + bytes((exterior,))
            packed = int.from_bytes(source, "little")
            for quiet in (0, 1):
                assert packed_two_tick_aperture(packed, units, 3, quiet) == (
                    two_tick_aperture(source, quiet, 3)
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


@pytest.mark.parametrize(
    ("parent", "growth", "roots"),
    (
        (bytes([10]) * (4 * PERIOD), (0, 1, 1, 0), (bytes(CONTEXT), bytes(CONTEXT))),
        (bytes(4 * PERIOD), (0, 1, 2, 0), (bytes(CONTEXT), bytes(CONTEXT))),
        (
            bytes(4 * PERIOD),
            (0, 1, 1, 0),
            (bytes([10]) * CONTEXT, bytes(CONTEXT)),
        ),
    ),
)
def test_graph_refuses_nonphysical_digits_or_phase(
    parent: bytes, growth: tuple[int, ...], roots: tuple[bytes, bytes]
) -> None:
    with pytest.raises(ValueError, match="source guard"):
        compile_hermite_graph(
            parent, growth, roots, max_states=40000, max_edges=400000, max_rounds=64
        )


def test_equal_bounded_output_does_not_authorize_the_next_outer_cut() -> None:
    left = bytearray(CONTEXT)
    right = bytearray(CONTEXT)
    left[28:34] = bytes((5, 8, 3, 8, 0, 6))
    right[28:34] = bytes((5, 8, 3, 8, 2, 6))
    # The admitted observations end at index 30. The next outer pair can
    # distinguish two words even when every issued output agrees.
    assert ordered_boundary_observation(
        0, bytes(left), (0, 0, 1, 1)
    ) == ordered_boundary_observation(0, bytes(right), (0, 0, 1, 1))
    assert (left[31], left[32]) == (8, 0)
    assert (right[31], right[32]) == (8, 2)
    assert left[32] // 5 == right[32] // 5


def test_equal_joined_support_does_not_authorize_a_later_carry() -> None:
    left = bytearray(CONTEXT)
    right = bytearray(CONTEXT)
    left[33:35] = bytes((6, 8))
    right[33:35] = bytes((6, 1))
    assert ordered_boundary_observation(
        0, bytes(left), (0, 0, 1, 1)
    ) == ordered_boundary_observation(0, bytes(right), (0, 0, 1, 1))
    assert (left[33], left[34]) == (6, 8)
    assert (right[33], right[34]) == (6, 1)
    assert left[34] // 5 != right[34] // 5


def test_grouped_exterior_preserves_first_state_and_edge_refusal(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse import hermite_band_graph as graph

    monkeypatch.setattr(graph, "PERIOD", 2)
    calls: list[int] = []

    def new_state(_source: int, _units: int, width: int, _quiet: int) -> bytes:
        calls.append(_source)
        return bytes((0, 0)) + bytes((2,)) * (width - 2)

    monkeypatch.setattr(graph, "packed_two_tick_aperture", new_state)
    source = (bytes(8), (1, 1, 1, 1), (bytes(CONTEXT), bytes((1,)) * CONTEXT))
    for edges, states, reason in (
        (0, 2, "edge budget"),
        (1, 2, "state budget"),
        (1, 3, "edge budget"),
        (4, 3, "edge budget"),
        (5, 3, "edge budget"),
    ):
        calls.clear()
        with pytest.raises(ValueError, match=reason):
            graph.compile_hermite_graph(
                *source, max_states=states, max_edges=edges, max_rounds=4
            )
        assert len(calls) == int(edges > 0)
