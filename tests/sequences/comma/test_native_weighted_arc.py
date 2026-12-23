"""The optional native local arc agrees with independently walked sectors."""

from __future__ import annotations

from collections.abc import Callable
from math import gcd
from typing import cast

import pytest

from number_compiler.kernels import native_comma_decimal_module


def _literal(
    f: int, x: int, entry: bool, exponent: int
) -> tuple[int, int, int, int, int]:
    boundary = 10**exponent
    current = f * boundary + x if entry else (f + 1) * boundary - x
    elapsed = 0
    while True:
        children = tuple(
            current + 10 * (current % 10) + leading
            for leading in range(1, 10)
            if str(current + 10 * (current % 10) + leading)[0] == str(leading)
        )
        elapsed += 1
        if len(children) != 1 or int(str(children[0])[0]) != f:
            break
        current = children[0]
    headroom = (f + 1) * boundary - current
    if not children:
        return elapsed, headroom, 0, 0, 0
    if len(children) == 2:
        return elapsed, headroom, 0, 0, f + 1
    next_f = f % 9 + 1
    return (
        elapsed,
        headroom,
        next_f,
        children[0] - next_f * boundary * (10 if f == 9 else 1),
        -1,
    )


def _residue(f: int, x: int, entry: bool, exponent: int) -> int:
    divisor = gcd(f, 10)
    anchor = (x if entry else -x) % divisor
    period = 10 // divisor
    displacement = sum(10 * ((anchor + j * f) % 10) + f for j in range(period))
    return pow(10, exponent, displacement) if entry else 0


WeightedArc = Callable[[int, int, int, int], tuple[int, ...]]


@pytest.fixture
def native_arc() -> WeightedArc:
    kernel = native_comma_decimal_module()
    if kernel is None:
        pytest.skip("optional comma native extension is absent")
    return cast(WeightedArc, kernel.weighted_arc)


@pytest.mark.requires_native
@pytest.mark.parametrize("f", range(1, 10))
@pytest.mark.parametrize(
    "entry,x", [(1, 0), (1, 5), (1, 60), (0, 1), (0, 2), (0, 59), (0, 100)]
)
def test_weighted_arc_matches_literal_sector(
    native_arc: WeightedArc, f: int, entry: int, x: int
) -> None:
    exponent = 3
    result = native_arc(f, x, _residue(f, x, bool(entry), exponent), entry)
    (
        _,
        _,
        _,
        _,
        _,
        headroom,
        next_f,
        next_x,
        fork,
        advance,
        scale,
        constant,
        denominator,
        immediate,
    ) = result
    expected = _literal(f, x, bool(entry), exponent)
    elapsed, remainder = divmod(scale * 10**exponent + constant, denominator)
    assert remainder == 0
    assert (elapsed, headroom, next_f, next_x, fork) == expected
    assert advance == int(f == 9 and fork == -1)
    assert immediate == int(not entry and f < 9 and x == 1)


@pytest.mark.parametrize("f", range(1, 10))
def test_arc_threshold_matches_division_at_each_prefix_boundary(f: int) -> None:
    period = 10 // gcd(f, 10)
    prefix: list[int] = []
    displacement = 0
    for index in range(period):
        prefix.append(displacement)
        displacement += 10 * ((index * f) % 10) + f
    offset = int(f < 9)
    seams = {0, displacement - 1}
    for value in prefix:
        crossing = displacement - value - offset
        seams.update(
            seam
            for seam in (crossing - 1, crossing, crossing + 1)
            if 0 <= seam < displacement
        )
    for seam in seams:
        division = min(
            -((seam + value + offset) // displacement) * period + index
            for index, value in enumerate(prefix)
        )
        threshold = displacement - seam - offset
        first = next(
            (
                index - period
                for index, value in enumerate(prefix)
                if value >= threshold
            ),
            0,
        )
        assert first == division


@pytest.mark.requires_native
@pytest.mark.parametrize("f", range(1, 10))
@pytest.mark.parametrize("exponent", [3, 4])
def test_native_arc_physical_entry_matches_literal(
    native_arc: WeightedArc, f: int, exponent: int
) -> None:
    result = native_arc(f, 0, _residue(f, 0, True, exponent), 1)
    elapsed, remainder = divmod(result[10] * 10**exponent + result[11], result[12])
    assert remainder == 0
    assert (elapsed, result[5], result[6], result[7], result[8]) == _literal(
        f, 0, True, exponent
    )
    assert result[9] == int(f == 9 and result[8] == -1)
    assert result[13] == 0


@pytest.mark.requires_native
def test_native_arc_synthetic_receiving_chart_refuses(native_arc: WeightedArc) -> None:
    # The seam 1 for f=1 yields headroom 90; its outgoing increment is 1,
    # so the putative receiving coordinate is -89 and cannot be admitted.
    with pytest.raises(ArithmeticError, match="invalid receiving chart"):
        native_arc(1, 0, 459, 1)


@pytest.mark.requires_native
def test_equal_seam_does_not_identify_elapsed_weight(native_arc: WeightedArc) -> None:
    left = native_arc(5, 0, 40, 1)
    right = native_arc(5, 60, 40, 1)
    assert left[0:4] == right[0:4] == (0, 20, 2, 60)
    assert (10**6 + left[11]) // left[12] == 33334
    assert (10**6 + right[11]) // right[12] == 33332


@pytest.mark.requires_native
def test_immediate_near_has_a_distinct_terminal(native_arc: WeightedArc) -> None:
    # Sector five's 4/9 orbit has the displacement 140 and the prefix 45.
    # Translating by one orbit would equate the seam if the immediate guard were lost.
    period_displacement, prefix = 140, 45
    immediate_headroom, interior_headroom = 1, 1 + period_displacement
    assert (-immediate_headroom - prefix) % period_displacement == (
        -interior_headroom - prefix
    ) % period_displacement
    immediate = native_arc(5, immediate_headroom, 0, 0)
    interior = native_arc(5, interior_headroom, 0, 0)
    assert immediate[6:9] == (6, 95, -1)
    assert interior[6:9] == (0, 0, 6)
    assert (immediate[13], interior[13]) == (1, 0)


@pytest.mark.requires_native
@pytest.mark.parametrize(
    "args", [(0, 0, 0, 1), (5, 95, 0, 1), (5, 0, 60, 1), (5, 1, 1, 0), (5, 0, 0, 2)]
)
def test_invalid_native_arc_coordinates_refuse(
    native_arc: WeightedArc, args: tuple[int, int, int, int]
) -> None:
    with pytest.raises(ValueError):
        native_arc(*args)


@pytest.mark.requires_native
def test_boolean_is_not_an_integer_coordinate(native_arc: WeightedArc) -> None:
    with pytest.raises(TypeError):
        native_arc(True, 0, 0, 1)
