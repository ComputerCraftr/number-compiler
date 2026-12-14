"""Independent integral support and precision controls for the donor backport."""

from itertools import product
from math import comb
from random import Random

import pytest

from number_compiler.arithmetic.automata.hasse_phase import LucasPhaseDemand
from number_compiler.arithmetic.automata.pointed_cauchy import (
    Layer,
    contract_binary_faces,
)


def _charge(_units: int) -> None:
    pass


@pytest.mark.parametrize("prime", (2, 3, 5))
@pytest.mark.parametrize("gap", (0, 1, 2, 3))
@pytest.mark.parametrize("signed", (False, True))
def test_64_wire_narrow_support(prime: int, gap: int, signed: bool) -> None:
    # Admitted binary paths have at most gap zero choices. Distinct paths
    # share the number of zero choices as a residual state.
    layers = tuple(
        tuple((j + 1 if j < gap else None, j) for j in range(min(i, gap) + 1))
        for i in range(64)
    )
    result = contract_binary_faces(
        layers,
        ((1,),) * (gap + 1),
        prime=prime,
        precision=9,
        signed=signed,
        charge=_charge,
    )
    expected = sum(comb(64, i) * ((-1) ** i if signed else 1) for i in range(gap + 1))
    assert result.values == (expected % prime**9,)
    assert result.lower == 64 - gap
    assert result.upper == 64
    assert result.evaluations == gap + 1
    assert result.residuals <= 65 * (gap + 1)


def test_puncture_fixed_zero_ports_before_evaluation() -> None:
    # An independent 64-port singleton with exactly sixteen selected ports.
    layers = (((None, 0),),) * 16 + (((0, None),),) * 48
    result = contract_binary_faces(
        layers, ((37, -19),), prime=2, precision=12, charge=_charge
    )
    assert (result.lower, result.upper, result.evaluations) == (16, 16, 1)
    assert result.values == (37, (-19) % 4096)


@pytest.mark.parametrize("prime", (2, 3, 5))
def test_random_finite_graph_against_literal_paths(prime: int) -> None:
    rng = Random(7103)
    for _ in range(60):
        depth = rng.randrange(1, 9)
        sizes = [1] + [rng.randrange(1, 6) for _ in range(depth)]
        layers: tuple[Layer, ...] = tuple(
            tuple(
                (
                    rng.choice([None, *range(sizes[i + 1])]),
                    rng.choice([None, *range(sizes[i + 1])]),
                )
                for _ in range(sizes[i])
            )
            for i in range(depth)
        )
        terminals = tuple(
            (rng.randrange(-15, 16), rng.randrange(-15, 16)) for _ in range(sizes[-1])
        )
        modulus = prime**6
        signed = bool(rng.randrange(2))
        expected = [0, 0]
        for bits in product((0, 1), repeat=depth):
            state: int | None = 0
            for layer, bit in zip(layers, bits, strict=True):
                assert state is not None
                state = layer[state][bit]
                if state is None:
                    break
            if state is not None:
                factor = (-1) ** (depth - sum(bits)) if signed else 1
                for i, v in enumerate(terminals[state]):
                    expected[i] += factor * v
        result = contract_binary_faces(
            layers, terminals, prime=prime, precision=6, charge=_charge, signed=signed
        )
        assert result.values == tuple(v % modulus for v in expected)


def test_sparse_phase_at_4096_bit_horizon() -> None:
    rng = Random(881)
    for _ in range(80):
        n = rng.randrange(256, 4097)
        offsets = sorted(rng.sample(range(n - 1), rng.randrange(4)))
        free = sum(1 << j for j in offsets)
        required = ((1 << (n - 1)) | rng.getrandbits(n - 1)) & ~free
        forbidden = ((1 << n) - 1) & ~(required | free)
        horizon = required + rng.randrange(1, free + 2)
        demand = LucasPhaseDemand(horizon, required, forbidden)
        period = rng.randrange(1, 37)
        expected = [0] * period
        for bits in product((0, 1), repeat=len(offsets)):
            tick = required + sum(
                bit << offset for bit, offset in zip(bits, offsets, strict=True)
            )
            if tick < horizon:
                expected[tick % period] += 1
        assert demand.masses(period, modulus=9) == tuple(v % 9 for v in expected)
        assert demand.masses(period, cap=2) == tuple(min(v, 2) for v in expected)


def test_empty_and_invalid_graphs() -> None:
    result = contract_binary_faces(
        (((None, None),),), ((1,),), prime=2, precision=4, charge=_charge
    )
    assert result.values == (0,)
    assert result.evaluations == 0
    with pytest.raises(ValueError, match="foreign"):
        contract_binary_faces(
            (((0, 7),),), ((1,),), prime=2, precision=4, charge=_charge
        )


@pytest.mark.parametrize(
    ("prime", "precision", "gap"), ((2, 1, 6), (2, 2, 4), (3, 1, 3), (5, 1, 2))
)
def test_plan_combines_equivalent_nodes_at_effective_precision(
    prime: int, precision: int, gap: int
) -> None:
    from number_compiler.arithmetic.automata.pointed_cauchy import CauchyPlan

    plan = CauchyPlan.issue(0, gap, prime, precision, _charge)
    modulus = prime ** (precision + plan.lift)
    assert len(plan.nodes) == len(set(node % modulus for node in plan.nodes))
    assert all(weight % modulus for weight in plan.weights)
    calls: list[int] = []
    coefficients = tuple(range(1, gap + 2))

    def evaluate(node: int, actual_modulus: int) -> tuple[int, ...]:
        calls.append(node)
        assert actual_modulus == modulus
        return (sum(c * node**i for i, c in enumerate(coefficients)) % modulus,)

    assert plan.recover(evaluate, _charge) == (sum(coefficients) % prime**precision,)
    assert len(calls) == len(plan.nodes)
    assert len(calls) < gap + 1


def test_direct_normalized_contraction_charges_the_endpoint() -> None:
    from number_compiler.arithmetic.automata.pointed_cauchy import contract_normalized

    charges: list[int] = []
    calls: list[int] = []

    def evaluate(point: int, modulus: int) -> tuple[int, ...]:
        calls.append(point)
        charges.append(7)
        return (37 % modulus,)

    values, evaluations, lift = contract_normalized(
        2, 7, 3, 2, evaluate, charges.append
    )
    assert (values, evaluations, lift) == ((1,), 0, 0)
    assert calls == [1]
    assert charges == [7]


def test_recover_propagates_accumulator_charge_refusal() -> None:
    from number_compiler.arithmetic.automata.pointed_cauchy import CauchyPlan

    plan = CauchyPlan.issue(0, 0, 3, 2, _charge)
    calls: list[int] = []

    def refuse(units: int) -> None:
        calls.append(units)
        raise RuntimeError("budget exhausted")

    with pytest.raises(RuntimeError, match="budget exhausted"):
        plan.recover(lambda _point, _modulus: (1, 2, 3), refuse)
    assert calls == [3]
