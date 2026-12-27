"""Compare the issued 5rev paired chart with a literal cyclic cell orbit."""

from number_compiler.arithmetic.automata.staircase_ring import (
    bounded_ring_terminal,
    checkpoint_terminal,
)


def _five_pair(row: bytes) -> bytes:
    """Apply both digit passes directly, with the preceding cyclic carry."""
    first = bytes(5 * (row[i - 1] % 2) + row[i] // 2 for i in range(10))
    return bytes(5 * (first[i] % 2) + first[i - 1] // 2 for i in range(10))


def _five_pair_inverse(row: bytes) -> bytes:
    first = bytes(2 * (row[(i + 1) % 10] % 5) + row[i] // 5 for i in range(10))
    return bytes(2 * (first[i] % 5) + first[(i + 1) % 10] // 5 for i in range(10))


def test_five_issued_chart_all_rotations_across_checkpoint() -> None:
    for rotation in range(10):
        anchor = bytes((9 - (i + rotation) % 10) for i in range(10))
        for direction in (1, -1):
            physical = anchor
            for index in range(132):
                pairs = direction * index
                word = bounded_ring_terminal(-pairs, inverse_checkpoint=True)
                assert word is not None
                expected = bytes(
                    9 - word[(i - pairs + rotation) % 10] for i in range(10)
                )
                assert physical == expected, (rotation, pairs)
                physical = (_five_pair if direction == 1 else _five_pair_inverse)(
                    physical
                )


def test_supplied_chart_uses_a_different_coordinate_convention() -> None:
    # The production decoder uses the ascending anchor; this is an explicit
    # chart-boundary check, not a rejection of identities in other charts.
    u = checkpoint_terminal(0)
    assert u is not None
    proposed = bytes(9 - u[(-1 - j) % 10] for j in range(10))
    production = bytes(9 - digit for digit in u)
    assert proposed == bytes(range(10))
    assert production == bytes(range(9, -1, -1))


def test_literal_physical_orientations_at_ticks_129_to_131() -> None:
    # Integer cyclic multiplication starts in the reflected chart. Odd ticks
    # are read in that chart and even ticks in the opposite chart.
    modulus = 9_999_999_999
    value = 123_456_789
    expected = {129: "6105383811", 130: "0526919058", 131: "4521895452"}
    for tick in range(132):
        word = f"{value:010d}"
        if tick in expected:
            assert (word if tick % 2 else word[::-1]) == expected[tick]
        value = int(f"{(5 * value) % modulus:010d}"[::-1])
