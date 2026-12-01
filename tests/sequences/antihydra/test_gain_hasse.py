"""Independent gain-variable coefficients from admitted source prefixes."""

from __future__ import annotations

from math import comb
from random import Random

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.gain_coefficient import (
    DyadicBinomial,
    gain_prefix_extent,
)
from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm


def literal_gain(horizon: int, order: int, precision: int, shifted: bool) -> int:
    mask = (1 << precision) - 1
    state = 8
    jet = [0 if shifted else 8] + [0] * order
    for tick in range(horizon):
        parity = state & 1
        state = (3 * state - parity) // 2
        jet = [
            (3 * value + (jet[index - 1] if index else 0)) & mask
            for index, value in enumerate(jet)
        ]
        jet[0] = (jet[0] + ((8 * shifted - parity) << tick)) & mask
    return jet[order]


def test_source_coefficients_against_independent_literal_jets() -> None:
    rng = Random(434311)
    for _ in range(120):
        horizon = rng.randrange(0, 180)
        order = rng.randrange(0, horizon + 4)
        precision = rng.randrange(1, 65)
        source = AntihydraArithmeticTerm(
            gain_prefix_extent(horizon, order, precision), shared_cache=False
        )
        for shifted in (False, True):
            got = source.gain_coefficient(horizon, order, precision, shifted=shifted)
            assert got.value == literal_gain(horizon, order, precision, shifted)
            assert got.prefix_steps == min(horizon, precision, max(0, horizon - order))
            if order > horizon:
                assert got.coefficient_terms == got.work_units == 0
            else:
                assert got.coefficient_terms == got.prefix_steps + 1
        assert source.published_result is None
        assert not source.physical_run_published


def test_dyadic_middle_and_successive_zero_residues() -> None:
    rng = Random(71)
    for precision in (1, 2, 8, 32, 96):
        engine = DyadicBinomial(precision)
        mask = (1 << precision) - 1
        for _ in range(40):
            n = rng.randrange(50, 3000)
            order = rng.randrange(17, n - 16)
            actual = engine.descending_coefficients(n, order, 12)
            expected = [
                (comb(n - i, order) * pow(3, n - i - order, 1 << precision)) & mask
                for i in range(12)
            ]
            assert actual == expected


def test_huge_orders_use_bounded_source_and_exact_edge_oracle() -> None:
    horizon = 1 << 4096
    precision = 96
    mask = (1 << precision) - 1
    for order in (9, horizon - 9, horizon, horizon + 1):
        extent = gain_prefix_extent(horizon, order, precision)
        source = AntihydraArithmeticTerm(extent, shared_cache=False)
        result = source.gain_coefficient(horizon, order, precision)
        state = 8
        prefix = [8]
        for tick in range(extent):
            parity = state & 1
            state = (3 * state - parity) // 2
            prefix.append(-parity << tick)
        expected = (
            sum(
                coefficient
                * comb(horizon - i, min(order, horizon - i - order))
                * pow(3, horizon - i - order, 1 << precision)
                for i, coefficient in enumerate(prefix)
                if horizon - i >= order
            )
            & mask
        )
        assert result.value == expected
        assert result.algorithm in ("edge", "zero")
        assert result.factorial_steps == 0
        assert source.published_result is None


def test_guard_and_source_mutation_rejected() -> None:
    with pytest.raises(ValueError, match="prefix extent"):
        AntihydraArithmeticTerm(7).gain_coefficient(100, 50, 8)
    with pytest.raises(ValueError, match="index exceeds"):
        gain_prefix_extent(1 << 4097, 0, 8)
    with pytest.raises(ValueError, match="invalid"):
        gain_prefix_extent(1, 0, 129)
    with pytest.raises(ValueError, match="work budget"):
        AntihydraArithmeticTerm(8).gain_coefficient(100, 50, 8, max_work=1_000_001)
    with pytest.raises(BlockContextBudgetExceeded, match="work budget"):
        AntihydraArithmeticTerm(8).gain_coefficient(100, 50, 8, max_work=1)
    source = AntihydraArithmeticTerm(8, shared_cache=False)
    workspace = source.arithmetic_image()
    node = workspace.sources[workspace.root_source.local_id]
    object.__setattr__(node, "residue", node.residue ^ 1)
    with pytest.raises(ValueError):
        source.gain_coefficient(100, 50, 8)
