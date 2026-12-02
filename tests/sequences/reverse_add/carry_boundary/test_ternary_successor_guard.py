"""Distinguish a ternary source's current boundary from its successor."""

from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


def test_equal_boundary_and_first_growth_do_not_determine_next_birth() -> None:
    # Units-first rows.  Their first two and last two digits agree, and
    # neither grows at the first step.  The changed center nevertheless
    # changes the carry through the following row.
    sources = ((0, 0, 0, 1, 1), (0, 0, 1, 1, 1))
    first = ((1, 1, 0, 1, 1), (1, 1, 2, 1, 1))
    second = ((2, 2, 0, 2, 2), (2, 2, 1, 0, 0, 1))

    assert sources[0][:2] == sources[1][:2]
    assert sources[0][-2:] == sources[1][-2:]
    assert len(first[0]) == len(first[1]) == len(sources[0])
    assert len(second[0]) == 5 and len(second[1]) == 6

    for source, next_row, next_next_row in zip(sources, first, second, strict=True):
        seed = sum(digit * 3**i for i, digit in enumerate(source))
        for tick, expected in ((1, next_row), (2, next_next_row)):
            term = ReverseAddPoweredTerm(seed, tick, base=3)
            workspace = term.source_workspace()
            try:
                assert tuple(workspace.iter_digits()) == expected
                assert workspace.width() == len(expected)
            finally:
                workspace.dispose()
