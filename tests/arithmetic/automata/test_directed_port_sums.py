"""Directed port sums remain observers of an independently checked stream."""

import pytest

from number_compiler.arithmetic.automata.directed_port_sums import DirectedPortSums
from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell
from number_compiler.sequences.five_reverse.padded_edge import five_padded_cell


def _paired(
    word: tuple[int, ...], multiplier: int
) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]:
    base = 10 // multiplier
    c1 = tuple(digit // base for digit in word)
    r1 = tuple(digit % base for digit in word)
    first = tuple(multiplier * digit + c1[i - 1] for i, digit in enumerate(r1))
    c2 = tuple(digit // base for digit in first)
    r2 = tuple(digit % base for digit in first)
    result = tuple(
        multiplier * digit + c2[(i + 1) % len(word)] for i, digit in enumerate(r2)
    )
    literal = tuple(
        stencil_cell(word[i - 1], digit, word[(i + 1) % len(word)])
        if multiplier == 2
        else five_padded_cell(word[(i + 1) % len(word)], digit, word[i - 1])
        for i, digit in enumerate(word)
    )
    assert result == literal
    return result, (c1, c2, r1, r2)


def _reflected(values: tuple[int, ...]) -> tuple[int, ...]:
    return values[:1] + values[:0:-1]


def _summed(multiplier: int, count: int) -> tuple[tuple[int, ...], ...]:
    word: tuple[int, ...] = (0, 7, 2)
    totals = [[0, 0, 0] for _ in range(4)]
    for _ in range(count):
        word, channels = _paired(word, multiplier)
        for total, row in zip(totals, channels, strict=True):
            for index, value in enumerate(_reflected(row)):
                total[index] += value
    return tuple(tuple(row) for row in totals)


@pytest.mark.parametrize(
    ("multiplier", "expected", "naive"),
    ((2, (9, 8, 10), (6, 7, 7)), (5, (39, 35, 34), (43, 41, 44))),
)
def test_q37_directed_complement_composition(
    multiplier: int, expected: tuple[int, ...], naive: tuple[int, ...]
) -> None:
    rows = _summed(multiplier, 9)
    c1, c2, r1, r2 = rows
    action = DirectedPortSums(multiplier, 9, 1, True, (c1, c2, r1, r2))
    doubled = action.then(action)
    assert doubled.channels == _summed(multiplier, 18)
    assert doubled.channels[0] == expected
    assert tuple(a + b for a, b in zip(c1, c1[1:] + c1[:1], strict=True)) == naive
    exact_parity = doubled.parity()[0]
    naive_parity = tuple(value % 2 for value in naive)
    assert exact_parity == tuple(value % 2 for value in expected)
    if multiplier == 5:
        assert exact_parity == naive_parity == (1, 1, 0)
    else:
        assert exact_parity != naive_parity
    assert action.then_parity(action) == doubled.parity()


def test_port_observer_rejects_invalid_domains() -> None:
    zero = ((0,), (0,), (0,), (0,))
    with pytest.raises(ValueError):
        DirectedPortSums(3, 1, 0, False, zero)
    with pytest.raises(ValueError):
        DirectedPortSums(2, 1, 0, False, ((2,), (0,), (0,), (0,)))
