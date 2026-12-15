"""Independent coefficient, local transport and exact support controls."""

from __future__ import annotations

from math import prod
from random import Random

import pytest

from number_compiler.arithmetic.automata.lucas_tensor import (
    BooleanFactor,
    EliminationPlan,
    TensorWork,
    contract_lucas_coefficient,
    count_boolean_support,
    lift_binary_table,
    pack_binary_table,
    packed_phase_coefficient,
    unpack_binary_table,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded


def _literal_coefficient(
    factors: tuple[BooleanFactor, ...], axes: tuple[int, ...]
) -> int:
    """Independent finite-difference oracle, only on a small test domain."""
    out = 0
    for mask in range(1 << len(axes)):
        live = {axis for i, axis in enumerate(axes) if mask >> i & 1}
        out += (-1) ** (len(axes) - mask.bit_count()) * prod(
            factor.values[
                sum(1 << j for j, axis in enumerate(factor.scope) if axis in live)
            ]
            for factor in factors
        )
    return out


@pytest.mark.parametrize(("prime", "precision"), ((2, 1), (2, 7), (3, 4), (5, 3)))
def test_random_factored_coefficients(prime: int, precision: int) -> None:
    rng = Random(813)
    for _ in range(160):
        n = rng.randrange(7)
        axes = tuple(i for i in range(n) if rng.randrange(2))
        factors: list[BooleanFactor] = []
        for _ in range(rng.randrange(1, 6)):
            scope = tuple(rng.sample(range(n), rng.randrange(n + 1)))
            factors.append(
                BooleanFactor(
                    scope, tuple(rng.randrange(-5, 6) for _ in range(1 << len(scope)))
                )
            )
        source = tuple(factors)
        expected = _literal_coefficient(source, axes) % prime**precision
        actual = contract_lucas_coefficient(
            source, axes, prime=prime, precision=precision
        )
        assert actual.value == expected


@pytest.mark.parametrize("prime", (2, 3, 5))
@pytest.mark.parametrize("gap", (0, 1, 2, 3))
def test_64_source_ports_with_pointed_newton_support(prime: int, gap: int) -> None:
    # Forty-eight ports are fixed zero by the requested Newton face.
    # Every selected axis is forced; optional shared factors widen the
    # degree support by exactly one each. No 2**64 table exists.
    source = tuple(BooleanFactor((i,), (0, 1)) for i in range(16))
    source += tuple(BooleanFactor((i,), (1, 4)) for i in range(16, 64))
    source += tuple(BooleanFactor((i,), (1, 3)) for i in range(gap))
    actual = contract_lucas_coefficient(
        source, tuple(range(16)), prime=prime, precision=8
    )
    assert actual.value == 3**gap % prime**8
    assert (actual.lower, actual.upper, actual.evaluations) == (16, 16 + gap, gap + 1)
    assert actual.max_separator <= 3


def test_packed_relabelled_local_factors() -> None:
    rng = Random(41)
    for width in range(1, 8):
        for _ in range(80):
            positions = tuple(rng.sample(range(width), rng.randrange(width + 1)))
            values = tuple(rng.randrange(2) for _ in range(1 << len(positions)))
            actual = unpack_binary_table(
                lift_binary_table(pack_binary_table(values), positions, width, {}),
                1 << width,
            )
            expected = tuple(
                values[sum((mask >> pos & 1) << j for j, pos in enumerate(positions))]
                for mask in range(1 << width)
            )
            assert actual == expected


@pytest.mark.parametrize("n", (64, 256))
def test_broad_overlapping_lucas_path(n: int) -> None:
    # f_i=1+x_i*x_(i+1). The full coefficient counts edge covers modulo 2.
    # Independent two-state recurrence: endpoints occupied, no adjacent gaps.
    source = tuple(BooleanFactor((i, i + 1), (1, 1, 1, 2)) for i in range(n - 1))
    a, b = 0, 1
    for _ in range(n - 2):
        a, b = b, a ^ b
    actual = contract_lucas_coefficient(source, tuple(range(n)))
    assert actual.value == b
    assert actual.evaluations == 0
    assert actual.max_separator == 2
    assert actual.packed_eliminations == n


def test_parity_cancellation_is_not_empty_support() -> None:
    equality = BooleanFactor((0, 1), (1, 0, 0, 1))
    assert contract_lucas_coefficient((equality,), (0, 1)).value == 0
    assert count_boolean_support((equality,), (0, 1)).value == 2
    assert count_boolean_support((), tuple(range(16))).value == 1 << 16
    assert count_boolean_support((BooleanFactor((), (0,)),), (0, 1)).value == 0
    with pytest.raises(ValueError, match="Boolean factors"):
        count_boolean_support((BooleanFactor((0,), (0, 2)),), (0,))


def test_budget_is_not_a_false_zero() -> None:
    source = (BooleanFactor((0, 1, 2), tuple(range(8))),)
    with pytest.raises(BlockContextBudgetExceeded, match="separator"):
        contract_lucas_coefficient(source, (0, 1, 2), max_width=2)
    with pytest.raises(BlockContextBudgetExceeded, match="work"):
        contract_lucas_coefficient(source, (0, 1, 2), max_work=1)
    with pytest.raises(ValueError, match="distinct|invalid"):
        BooleanFactor((0, 0), (0, 1, 0, 1))


def test_packed_phase_against_literal_selection() -> None:
    rng = Random(341)
    for period in range(1, 37):
        for _ in range(100):
            horizon = rng.randrange(1000)
            required = rng.randrange(1024)
            forbidden = rng.randrange(1024) & ~required
            expected = 0
            for tick in range(horizon):
                if tick & required == required and not tick & forbidden:
                    expected ^= 1 << (tick % period)
            assert (
                packed_phase_coefficient(horizon, required, forbidden, period)
                == expected
            )


def test_narrow_aperture_reuses_topology_schedule(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.automata import lucas_tensor

    calls: list[tuple[tuple[int, ...], ...]] = []
    original = lucas_tensor.schedule_elimination

    def observe(
        scopes: tuple[tuple[int, ...], ...], work: lucas_tensor.TensorWork
    ) -> lucas_tensor.EliminationPlan:
        calls.append(scopes)
        return original(scopes, work)

    monkeypatch.setattr(lucas_tensor, "schedule_elimination", observe)
    axes = tuple(range(4))
    first = tuple(BooleanFactor((i,), (0, i + 1)) for i in axes)
    first += (BooleanFactor((0,), (1, 2)), BooleanFactor((1,), (1, 3)))
    first += (BooleanFactor((2,), (1, 4)),)
    actual = contract_lucas_coefficient(first, axes, prime=3, precision=8)
    assert actual.evaluations > 1
    assert len(calls) == 1
    assert actual.value == _literal_coefficient(first, axes) % 3**8
    second = first[:-1] + (BooleanFactor((2,), (1, 5)),)
    actual_second = contract_lucas_coefficient(second, axes, prime=3, precision=8)
    assert len(calls) == 2
    assert actual_second.value == _literal_coefficient(second, axes) % 3**8
    assert actual_second.value != actual.value


def test_elimination_schedule_refuses_changed_topology() -> None:
    from number_compiler.arithmetic.automata import lucas_tensor

    work = lucas_tensor.TensorWork(10_000, 3)
    plan = lucas_tensor.schedule_elimination(((0,), (0, 1)), work)
    factors = [
        lucas_tensor.TensorFactor((0,), (1, 2)),
        lucas_tensor.TensorFactor((1, 0), (1, 2, 3, 4)),
    ]
    with pytest.raises(ValueError, match="topology"):
        lucas_tensor.eliminate_scheduled(factors, 9, work, plan)


def test_work_charge_cannot_restore_a_spent_budget() -> None:
    from number_compiler.arithmetic.automata.lucas_tensor import TensorWork

    work = TensorWork(10, 2)
    work.charge(7)
    with pytest.raises(ValueError, match="nonnegative"):
        work.charge(-6)
    assert work.used == 7
    with pytest.raises(BlockContextBudgetExceeded):
        work.charge(4)


def test_support_punctures_fixed_source_before_separator_planning() -> None:
    n = 128
    source = (BooleanFactor((0,), (0, 1)),) + tuple(
        BooleanFactor((i, i + 1), (1, 0, 0, 1)) for i in range(n - 1)
    )
    result = count_boolean_support(source, tuple(range(n)), max_width=2)
    assert result.value == 1
    assert result.evaluations == 0 and result.max_separator <= 2
    bad = source + (BooleanFactor((n - 1,), (1, 0)),)
    assert count_boolean_support(bad, tuple(range(n)), max_width=2).value == 0


@pytest.mark.parametrize("prime", (2, 3, 5))
def test_unit_cauchy_points_contract_original_source_topology(
    prime: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.arithmetic.automata import lucas_tensor

    # All twelve source coordinates contribute a top mode, but the local
    # floors are zero. The normalization must divide a global w**12.
    # A unit interpolation coordinate permits this without precision loss.
    axes = tuple(range(12))
    factors = tuple(BooleanFactor((i,), (2, 5)) for i in axes)
    factors += (BooleanFactor((0,), (1, 3)), BooleanFactor((1,), (1, 4)))
    calls: list[tuple[tuple[int, ...], ...]] = []
    original = lucas_tensor.schedule_elimination

    def observe(
        scopes: tuple[tuple[int, ...], ...], work: TensorWork
    ) -> EliminationPlan:
        calls.append(scopes)
        return original(scopes, work)

    monkeypatch.setattr(lucas_tensor, "schedule_elimination", observe)
    actual = contract_lucas_coefficient(
        factors, axes, prime=prime, precision=8, max_width=1
    )
    assert actual.value == _literal_coefficient(factors, axes) % prime**8
    assert (actual.lower, actual.upper, actual.evaluations, actual.precision_lift) == (
        12,
        14,
        3,
        0,
    )
    assert calls == [tuple(f.scope for f in factors)]


def test_parallel_coordinate_quotient_before_wide_separator() -> None:
    # Each individual relation is two-wire, but the old induced separator
    # was the full 14-wire clique. All axes are the SAME free coordinate.
    n = 14
    axes = tuple(range(n))
    factors = tuple(
        BooleanFactor((i, j), (1, 0, 0, 1)) for i in axes for j in range(i + 1, n)
    )
    exact = count_boolean_support(factors, axes, max_width=2)
    assert exact.value == 2 and exact.max_separator <= 2
    signed = factors + tuple(BooleanFactor((i,), (-1, 1)) for i in axes)
    result = contract_lucas_coefficient(signed, axes, prime=2, precision=2, max_width=2)
    assert result.value == 2 and result.max_separator <= 2
    bad = factors + (BooleanFactor((0, 1), (0, 1, 1, 0)),)
    assert count_boolean_support(bad, axes, max_width=2).value == 0
    alternating = tuple(BooleanFactor((i, i + 1), (0, 1, 1, 0)) for i in range(n - 1))
    assert count_boolean_support(alternating, axes, max_width=2).value == 2


def test_affine_rank_without_a_dense_separator() -> None:
    # One global affine constraint and its overlapping local charts;
    # a table over all sixteen coordinates would exceed the wire cap.
    axes = tuple(range(16))
    factors = (
        BooleanFactor(axes, tuple(int(m.bit_count() % 2 == 0) for m in range(1 << 16))),
    )
    exact = count_boolean_support(factors, axes, max_width=2)
    assert exact.value == 1 << 15 and exact.max_separator == 0
    opposite = (BooleanFactor(axes, tuple(1 - v for v in factors[0].values)),)
    assert count_boolean_support(factors + opposite, axes, max_width=2).value == 0


def test_affine_rank_random_constraints() -> None:
    rng = Random(419)
    for _ in range(100):
        axes = tuple(range(8))
        factors = tuple(
            BooleanFactor(
                scope,
                tuple(int(m.bit_count() % 2 == bit) for m in range(1 << len(scope))),
            )
            for scope, bit in (
                (tuple(rng.sample(axes, rng.randrange(3, 7))), rng.randrange(2))
                for _ in range(5)
            )
        )
        expected = sum(
            all(
                f.values[sum(((m >> a) & 1) << j for j, a in enumerate(f.scope))]
                for f in factors
            )
            for m in range(1 << 8)
        )
        assert count_boolean_support(factors, axes, max_width=2).value == expected
