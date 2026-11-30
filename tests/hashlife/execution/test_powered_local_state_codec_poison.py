"""Exact pointed readouts for both powered families."""

from collections.abc import Callable

import pytest

from number_compiler.sequences.collatz.execution.block_power import PoweredCollatzTerm
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


@pytest.mark.parametrize(
    ("term", "coordinate", "expected"),
    (
        (lambda: ReverseAddPoweredTerm(196, 16), 0, 8),
        (lambda: PoweredCollatzTerm(27, 16), 0, 1),
    ),
    ids=("reverse-add", "collatz"),
)
def test_certified_powered_observation_remains_exact(
    term: Callable[[], ReverseAddPoweredTerm | PoweredCollatzTerm],
    coordinate: int,
    expected: int,
) -> None:
    powered = term()
    assert powered.width() > 0
    assert powered.digit(coordinate) == expected
