"""Check production rational carry against the certified source cone."""

from fractions import Fraction

from number_compiler.sequences.double_reverse.rational import iterate_repeating


def _digit(value: Fraction, position: int) -> int:
    scale: int = 10**position
    return (value.numerator * scale // value.denominator) % 10


def _cone(position: int, pairs: int) -> int:
    motif: tuple[int, ...] = (1, 4, 2, 8, 5, 7)
    row = [
        motif[(j - 1) % 6] if j >= 1 else 0
        for j in range(position - pairs, position + pairs + 1)
    ]
    for _ in range(pairs):
        right = [(2 * row[j] + (2 * row[j - 1] // 10)) % 10 for j in range(1, len(row))]
        row = [
            (2 * right[j] + (2 * right[j + 1] // 10)) % 10
            for j in range(len(right) - 1)
        ]
    return row[0]


def test_production_agrees_with_certified_cone_and_fixed_boundary() -> None:
    for pairs in range(9):
        value = iterate_repeating(Fraction(1, 7), 2 * pairs, 100_000)
        for position in range(1, pairs + 8):
            assert _digit(value, position) == _cone(position, pairs)
    assert _digit(iterate_repeating(Fraction(1, 7), 2, 100_000), 1) == 5


def test_every_stencil_on_a_nonterminating_source() -> None:
    # Embed the triple in the first three decimals, followed by recurring 3.
    for triple in range(1000):
        source = Fraction(3 * triple + 1, 3000)
        left, middle, right = map(int, f"{triple:03d}")
        expected = (
            4 * (middle % 5)
            + 2 * int(left >= 5)
            + int(2 * (right % 5) + int(middle >= 5) >= 5)
        ) % 10
        assert _digit(iterate_repeating(source, 2, 128), 2) == expected


def test_moving_cut_two_cycles_and_fixed_counterexample() -> None:
    motif: tuple[int, ...] = (1, 4, 2, 8, 5, 7)
    value = Fraction(1, 7)
    moving: list[int] = []
    for pairs in range(156):
        if pairs == 1:
            assert _digit(value, 1) == 5
            assert motif[0] == 7
        for offset in range(6):
            assert _digit(value, pairs + 1 + offset) == motif[(pairs + offset) % 6]
        moving.append(_digit(value, pairs + 1))
        right = tuple(
            (2 * d + int(motif[i - 1] >= 5)) % 10 for i, d in enumerate(motif)
        )
        motif = tuple(
            (2 * d + int(right[(i + 1) % 6] >= 5)) % 10 for i, d in enumerate(right)
        )
        value = iterate_repeating(value, 2, 4096)
    assert moving[:78] == moving[78:]
    assert all(moving[0] != moving[lag] for lag in (39, 26, 6))
