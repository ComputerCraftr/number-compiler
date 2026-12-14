"""Independent gain-variable coefficients from admitted source prefixes."""

from __future__ import annotations

from math import comb
from random import Random

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.gain_coefficient import (
    DyadicBinomial,
    GainWork,
    gain_prefix_extent,
    gain_support_is_zero,
)
from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm
from tests.support.gain_reference import gain_reference, literal_gain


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
            assert got.value == literal_gain(horizon, order, precision, excess=shifted)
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
    for order in (9, horizon - 9, horizon, horizon + 1):
        extent = gain_prefix_extent(horizon, order, precision)
        source = AntihydraArithmeticTerm(extent, shared_cache=False)
        result = source.gain_coefficient(horizon, order, precision)
        expected = gain_reference(horizon, order, precision)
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


def test_astronomical_kummer_support_puncture(monkeypatch: pytest.MonkeyPatch) -> None:
    rng = Random(55)
    horizon = (1 << 4095) | rng.getrandbits(4095)
    order = (1 << 4094) | rng.getrandbits(4094)
    precision = 16
    extent = gain_prefix_extent(horizon, order, precision)
    assert all(
        order.bit_count()
        + (horizon - i - order).bit_count()
        - (horizon - i).bit_count()
        >= precision
        for i in range(extent + 1)
    )

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("vanished covector opened its source or factorials")

    monkeypatch.setattr(AntihydraArithmeticTerm, "arithmetic_image", forbidden)
    monkeypatch.setattr(
        "number_compiler.sequences.antihydra.gain_hasse.contract_gain_coefficient",
        forbidden,
    )
    for shifted in (False, True):
        term = AntihydraArithmeticTerm(extent, shared_cache=False)
        result = term.gain_coefficient(horizon, order, precision, shifted=shifted)
        assert result.value == result.coefficient_terms == result.factorial_steps == 0
        assert result.algorithm == "lucas-zero"
        assert term.arithmetic_workspace is None


def test_live_odd_binomial_bypasses_zero_support_scan() -> None:
    horizon = (1 << 1024) - 1
    order = horizon >> 1
    work = GainWork(1_000_000)
    assert not gain_support_is_zero(horizon, order, 8, work=work)
    assert work.used == 0
