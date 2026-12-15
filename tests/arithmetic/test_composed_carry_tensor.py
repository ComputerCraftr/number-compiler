"""Exact four-by-four diagonal carry factors before a source row is opened."""

from collections.abc import Callable
from itertools import product

import pytest

from number_compiler.arithmetic.automata.lucas_tensor import (
    BooleanFactor,
    contract_lucas_coefficient,
    count_boolean_support,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded

Port = tuple[tuple[int, ...], int | None, int]


def _factors(
    multiplier: int, phase: int, side: int = 4
) -> tuple[tuple[BooleanFactor, ...], tuple[int, ...]]:
    # Every free boundary port is binary, while every quinary boundary
    # port is fixed. Internal ports are shared, NOT independent copies.
    axes = 0
    factors: list[BooleanFactor] = []

    def port(radix: int, value: int | None = None) -> Port:
        nonlocal axes
        width = 0 if value is not None else (radix - 1).bit_length()
        scope = tuple(range(axes, axes + width))
        axes += width
        return scope, value, radix

    west: list[Port] = []
    south: list[Port] = []
    for i in range(side):
        r = multiplier if (phase + i) % 2 else 10 // multiplier
        west.append(port(r, i % r if r == 5 else None))
        r = 10 // r
        south.append(port(r, (i + 1) % r if r == 5 else None))

    def add(ports: tuple[Port, ...], predicate: Callable[..., bool]) -> None:
        scope = tuple(a for p in ports for a in p[0])
        values: list[int] = []
        for mask in range(1 << len(scope)):
            decoded: list[int] = []
            offset = 0
            for fields, fixed, _radix in ports:
                if fixed is None:
                    value = (mask >> offset) & ((1 << len(fields)) - 1)
                    offset += len(fields)
                else:
                    value = fixed
                decoded.append(value)
            values.append(
                int(
                    all(v < p[2] for v, p in zip(decoded, ports, strict=True))
                    and predicate(*decoded)
                )
            )
        factors.append(BooleanFactor(scope, tuple(values)))

    def nonzero(digit: int) -> bool:
        return digit != 0

    for i in range(side):
        w = west[i]
        for j in range(side):
            s = south[j]
            e, n = port(s[2]), port(w[2])
            odd = (phase + i + j) % 2

            def gate(a: int, b: int, c: int, d: int, odd: int = odd) -> bool:
                z = multiplier * b + a if odd else multiplier * a + b
                q, r = divmod(z, 10 // multiplier)
                return (c, d) == ((r, q) if odd else (q, r))

            add((w, s, e, n), gate)
            w, south[j] = e, n
        if i == side - 1:
            add((w,), nonzero)
    return tuple(factors), tuple(range(axes))


def _literal(multiplier: int, phase: int, side: int = 4) -> int:
    # Independent physical oracle enumerates only the sixteen boundary
    # assignments. The internal carry wires are uniquely determined.
    result = 0
    for inputs in product((0, 1), repeat=side):
        free = iter(inputs)
        west: list[int] = []
        south: list[int] = []
        for i in range(side):
            r = multiplier if (phase + i) % 2 else 10 // multiplier
            west.append(i % r if r == 5 else next(free))
            r = 10 // r
            south.append((i + 1) % r if r == 5 else next(free))
        w = 0
        for i, w in enumerate(west):
            for j in range(side):
                if (i + j + phase) % 2:
                    value = multiplier * south[j] + w
                    w, south[j] = (
                        value % (10 // multiplier),
                        value // (10 // multiplier),
                    )
                else:
                    value = multiplier * w + south[j]
                    w, south[j] = (
                        value // (10 // multiplier),
                        value % (10 // multiplier),
                    )
        result += w != 0
    return result


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("phase", (0, 1))
def test_composed_four_by_four_carry_support(multiplier: int, phase: int) -> None:
    factors, axes = _factors(multiplier, phase)
    signed = factors + tuple(BooleanFactor((a,), (-1, 1)) for a in axes)
    # Degree support is broad here. Exact signed coefficient contraction
    # uses the original source coordinate graph at w=1, not interpolation.
    actual = contract_lucas_coefficient(
        signed, axes, prime=2, precision=5, max_width=12, max_work=1_000_000
    )
    assert actual.value == _literal(multiplier, phase)
    assert actual.value > 0 and actual.value % 2 == 0
    assert actual.evaluations == 0 and actual.max_separator <= 11
    assert len(axes) == 68
    exact = count_boolean_support(factors, axes, max_width=12, max_work=1_000_000)
    assert exact.value == actual.value
    with pytest.raises(BlockContextBudgetExceeded):
        contract_lucas_coefficient(
            signed, axes, prime=2, precision=5, max_width=12, max_work=actual.work - 1
        )


@pytest.mark.parametrize("multiplier,phase", ((2, 0), (2, 1), (5, 0), (5, 1)))
@pytest.mark.parametrize("side", (8, 12))
def test_large_square_unique_extension(multiplier: int, phase: int, side: int) -> None:
    factors, axes = _factors(multiplier, phase, side)
    expected = _literal(multiplier, phase, side)
    exact = count_boolean_support(factors, axes, max_width=12, max_work=1_000_000)
    assert exact.value == expected
    assert exact.max_separator <= side
    signed = factors + tuple(BooleanFactor((a,), (-1, 1)) for a in axes)
    actual = contract_lucas_coefficient(
        signed, axes, prime=2, precision=side + 1, max_width=12, max_work=1_000_000
    )
    assert actual.value == expected
    assert actual.max_separator <= side
    with pytest.raises(BlockContextBudgetExceeded):
        count_boolean_support(factors, axes, max_width=12, max_work=exact.work - 1)
