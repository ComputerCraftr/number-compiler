"""The shared local radix response owns no source or exterior authority."""

from itertools import product

import pytest

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.sequences.double_reverse.parent_relative_rails import (
    relative_cell_with_carry,
)


@pytest.mark.parametrize(
    "radix,multiplier", [(6, 2), (6, 3), (10, 2), (10, 5), (14, 2)]
)
def test_all_local_triples_and_ordered_outputs(radix: int, multiplier: int) -> None:
    action = OrderedRadixResponse(radix, multiplier)
    assert action.carries == tuple(
        digit // (radix // multiplier) for digit in range(radix)
    )
    for left, middle, right in product(range(radix), repeat=3):
        first = multiplier * middle % radix + multiplier * left // radix
        second = multiplier * right % radix + multiplier * middle // radix
        expected = multiplier * first % radix + multiplier * second // radix
        assert action.open_window(bytes((left, middle, right))) == bytearray(
            (expected,)
        )
        if (radix, multiplier) == (10, 2):
            assert expected == relative_cell_with_carry(right, middle, int(left >= 5))
    window = bytes((0, radix - 1, 1, 0, radix - 1))
    assert action.open_window(window) == bytearray(
        action.open_window(window[index : index + 3])[0] for index in range(3)
    )


@pytest.mark.parametrize(
    "radix,multiplier", [(True, 2), (6, True), (6, 4), (1, 1), (257, 1)]
)
def test_invalid_action_domain(radix: int, multiplier: int) -> None:
    with pytest.raises((TypeError, ValueError)):
        OrderedRadixResponse(radix, multiplier)


def test_invalid_open_windows_are_refused() -> None:
    action = OrderedRadixResponse(6, 2)
    with pytest.raises(TypeError):
        action.open_window((1, 2, 3))  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="at least three"):
        action.open_window(b"\x01\x02")
    with pytest.raises(ValueError, match="invalid digit"):
        action.open_window(b"\x01\x02\x06")
