"""Independent finite and physical controls for directed defect edge ports."""

from itertools import product
from random import Random

import pytest

from number_compiler.arithmetic.automata.reflected_defect_ports import (
    edge_pair,
    pair_port,
    stationary_defect_arena,
)


def _literal_cell(multiplier: int, left: int, right: int) -> int:
    digits = (left % 10, left // 10, right % 10, right // 10)
    first = tuple(
        multiplier * a % 10 + multiplier * b // 10
        for a, b in zip(digits, digits[1:], strict=False)
    )
    low = multiplier * first[1] % 10 + multiplier * first[0] // 10
    high = multiplier * first[2] % 10 + multiplier * first[1] // 10
    return low + 10 * high


def _literal_chart_digit(multiplier: int, value: str, pairs: int, chart: int) -> int:
    origin, direction = 0, 1
    for _ in range(2 * pairs):
        reversed_word = value[::-1]
        origin += direction * (len(value) - 1)
        direction = -direction
        significant = reversed_word.lstrip("0")
        origin += direction * (len(reversed_word) - len(significant))
        value = str(multiplier * int(significant or "0"))
        origin -= direction * (len(value) - len(significant))
    position = (chart - origin) * direction
    assert 0 <= position < len(value)
    return int(value[position])


@pytest.mark.parametrize("multiplier", (2, 5))
def test_exact_pair_factor_and_ordered_state_composition(multiplier: int) -> None:
    for left, right in product(range(100), repeat=2):
        assert edge_pair(multiplier, left, pair_port(multiplier, right)) == (
            _literal_cell(multiplier, left, right)
        )
    arena = stationary_defect_arena(multiplier)
    first_action, second_action = arena.leaf(19), arena.leaf(81)
    joined = arena.compose(first_action, second_action)
    for inlet in range(10):
        assert arena.apply(joined, inlet) == arena.apply(
            second_action, arena.apply(first_action, inlet)
        )
        assert arena.apply(joined, inlet, reverse=True) == arena.apply(
            first_action, arena.apply(second_action, inlet)
        )


@pytest.mark.parametrize(
    ("multiplier", "tiles"),
    ((2, ("029703297", "029702967")), (5, ("079207692", "079207923"))),
)
def test_single_defect_edge_matches_literal_physical_digits(
    multiplier: int, tiles: tuple[str, str]
) -> None:
    rng = Random(multiplier)
    arena = stationary_defect_arena(multiplier)
    for pairs in (1, 2, 4, 8, 16, 32):
        for _ in range(5):
            word = "".join(rng.choice(tiles) for _ in range(2 * (pairs + 32)))
            lsd = word[::-1]
            cells = tuple(
                int(lsd[i]) + 10 * int(lsd[i + 1]) for i in range(0, len(lsd), 2)
            )
            assert all(
                _literal_cell(multiplier, current, neighbor) == current
                for current, neighbor in zip(cells, cells[1:], strict=False)
            )
            defect = pairs + 18
            changed = list(cells)
            changed[defect] = rng.randrange(100)
            source = "3333" + "".join(f"{cell:02d}" for cell in reversed(changed))
            inlet = pair_port(multiplier, changed[defect])
            intervening = list(reversed(cells[defect - pairs + 1 : defect]))
            if intervening:
                action = arena.leaf(intervening[0])
                for cell in intervening[1:]:
                    action = arena.compose(action, arena.leaf(cell))
                inlet = arena.apply(action, inlet)
            expected = edge_pair(multiplier, cells[defect - pairs], inlet)
            lsd_chart = 2 * (defect - pairs) + pairs
            chart = len(source) - 1 - lsd_chart
            observed = _literal_chart_digit(
                multiplier, source, pairs, chart
            ) + 10 * _literal_chart_digit(multiplier, source, pairs, chart - 1)
            assert observed == expected


@pytest.mark.parametrize("multiplier", (2, 5))
def test_invalid_port_domains_are_rejected(multiplier: int) -> None:
    with pytest.raises(ValueError):
        edge_pair(multiplier, 100, 0)
    with pytest.raises(ValueError):
        edge_pair(multiplier, 0, 10)
    with pytest.raises((TypeError, ValueError)):
        pair_port(multiplier, True)
    with pytest.raises(ValueError):
        stationary_defect_arena(3)
