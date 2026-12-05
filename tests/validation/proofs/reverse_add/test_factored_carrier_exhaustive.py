"""All admissible symmetric decimal pair fields through width eight.

The two largest widths are partitioned so each node fits the unchanged
diagnostic guard. These are explicit validation tests, outside the unit gate.
"""

from dataclasses import replace
from itertools import product

import pytest

from devtools.experiments.reverse_add.factored_carrier import (
    FactoredReverseCarrier,
    TemporalCell,
)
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
        pytest.param(
            width,
            first,
            marks=(pytest.mark.exhaustive, pytest.mark.explicit_exhaustive),
        )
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


@pytest.mark.parametrize("width", (7, 8))
@pytest.mark.parametrize("first", (0, 9, 18))
def test_factored_successor_wide_boundary_samples(width: int, first: int) -> None:
    # The shared oracle forbids reconstructing a pair word in the receiver.
    report = exhaustive(width, first, limit=2)
    assert report["cases"] == 2
    assert not report["complete_partition"]


@pytest.mark.parametrize(
    ("field", "kind"), (("domain", "domain"), ("f5", "f5"), ("half", "bool"))
)
def test_exhaustive_comparison_rejects_corrupt_output_plane(
    field: str, kind: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    successor = FactoredReverseCarrier.successor

    def corrupt(
        carrier: FactoredReverseCarrier, source: TemporalCell
    ) -> tuple[TemporalCell, int]:
        output, growth = successor(carrier, source)
        width = carrier.planes.resolve(output.domain, "domain").length
        invalid = carrier.planes.constant(kind, 1, width)
        return replace(output, **{field: invalid}), growth

    monkeypatch.setattr(FactoredReverseCarrier, "successor", corrupt)
    with pytest.raises(AssertionError):
        exhaustive(2, 0, 1)
