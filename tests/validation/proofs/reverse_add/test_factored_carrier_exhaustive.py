"""All admissible symmetric decimal pair fields through width eight.

The two largest widths are partitioned so each node fits the unchanged
diagnostic guard. These are explicit validation tests, outside the unit gate.
"""

from itertools import product

import pytest

from devtools.experiments.reverse_add.reverse_factored_carrier import exhaustive
from number_compiler.arithmetic.automata.program_word import CanonicalWord, from_values


@pytest.fixture(scope="module")
def canonical_plane_atoms() -> tuple[CanonicalWord, ...]:
    """Keep words over the five-symbol plane alphabet through half of width eight."""
    return tuple(
        from_values(symbols)
        for width in range(1, 5)
        for symbols in product(range(5), repeat=width)
    )


@pytest.mark.usefixtures("canonical_plane_atoms")
@pytest.mark.parametrize(
    ("width", "first"),
    [(width, None) for width in range(1, 7)]
    + [
        pytest.param(width, first, marks=pytest.mark.exhaustive)
        for width in (7, 8)
        for first in range(19)
    ],
)
def test_factored_successor_all_symmetric_fields(width: int, first: int | None) -> None:
    report = exhaustive(width, first)
    expected = 19 ** (width // 2) * (10 if width % 2 else 1)
    if first is not None:
        expected //= 19
    assert report["complete_partition"]
    assert report["cases"] == expected
