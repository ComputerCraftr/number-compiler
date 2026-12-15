"""Source-issued one-tick binary motif and its physical correction."""

from collections.abc import Generator
from contextlib import contextmanager
from fractions import Fraction
from typing import NoReturn
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.dyadic_unit_phase import dyadic_borrow_frontier
from number_compiler.hashlife.execution.dyadic_return_actions import append_source
from number_compiler.hashlife.execution.dyadic_return_records import (
    DyadicReturnSourceRecord,
)
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_x15_source_morphism as owner
from number_compiler.sequences.antihydra.arithmetic_images import (
    AntihydraArithmeticImageWorkspace,
)
from number_compiler.sequences.antihydra.mahler_carry_quotient import (
    issued_weighted_carry,
)
from number_compiler.sequences.antihydra.mahler_finite_safety import (
    certify_finite_safety,
)
from number_compiler.sequences.antihydra.mahler_x15_source_morphism import (
    X15CarryMorphism,
)


@contextmanager
def _issued(
    source_h: int,
) -> Generator[tuple[X15CarryMorphism, RunArithmeticWorkspace]]:
    ledger = ResourceLedger()
    workspace = AntihydraArithmeticImageWorkspace(ledger, 1, shared_cache=False)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "x15-binary-motif-test")
    try:
        source_id = append_source(
            workspace,
            DyadicReturnSourceRecord(
                source_h & 1, 1, source_h >> 1, None, None, None, 0, True
            ),
        )
        origin = workspace.scheduler.source_image_origin(workspace, source_id)
        source = workspace.scheduler.source_image_view(workspace, origin)
        with scratch.scope():
            carry = issued_weighted_carry(
                workspace,
                source,
                workspace.root_action,
                reserve_bits=scratch.require_bits,
            )
            yield carry.x15_morphism(reserve_bits=scratch.require_bits), scratch
    finally:
        workspace.dispose()


def _source(motif: int, width: int, position: int) -> int:
    repeated = motif * (((1 << width) - 1) // 7)
    return (1 << (position + width)) | (repeated << position) | ((1 << position) - 1)


@pytest.mark.parametrize("motif", range(1, 7))
@pytest.mark.parametrize("position", (0, 5, 17))
@pytest.mark.parametrize("high_lift", (0, 1 << 2048))
def test_issued_motif_consumes_exact_carries_and_physical_borrow(
    motif: int, position: int, high_lift: int
) -> None:
    width = 48
    source_h = _source(motif, width, position) | high_lift
    with _issued(source_h) as (morphism, scratch):
        raw = 15 * source_h
        correction = 5 * (source_h & 1)
        low_mask = (1 << position) - 1
        high_mask = (1 << (position + width)) - 1
        with patch.object(
            owner, "compute_dyadic_borrow_frontier", side_effect=AssertionError
        ):
            frontier = morphism.dyadic_borrow_frontier(
                (position,), chunk_width=width, reserve_bits=scratch.require_bits
            )
        span = owner._one_tick_binary_motif(  # pyright: ignore[reportPrivateUsage]
            source_h, source_h & 1, position, width
        )
        assert span is not None
        assert span.raw_carry_in == (15 * (source_h & low_mask)) >> position
        assert span.raw_carry_out == (15 * (source_h & high_mask)) >> (position + width)
        assert span.correction_carry_in == (5 * ((source_h & 1) & low_mask)) >> position
        assert span.correction_carry_out == (5 * ((source_h & 1) & high_mask)) >> (
            position + width
        )
        cut = frontier.cuts[0]
        assert cut.raw_chunk == (raw >> position) & ((1 << width) - 1)
        assert cut.correction_chunk == (correction >> position) & ((1 << width) - 1)
        assert cut.physical_chunk == ((raw - correction) >> position) & (
            (1 << width) - 1
        )
        assert cut.borrow_in == int((raw & low_mask) < (correction & low_mask))
        assert cut.borrow_out == int((raw & high_mask) < (correction & high_mask))


def test_nonmotif_and_budget_refuse_before_publication() -> None:
    width, position = 48, 5
    source_h = _source(5, width, position) ^ (1 << (position + 17))
    with _issued(source_h) as (morphism, scratch):
        with patch.object(
            owner,
            "compute_dyadic_borrow_frontier",
            wraps=dyadic_borrow_frontier,
        ) as fallback:
            cut = morphism.dyadic_borrow_frontier(
                (position,), chunk_width=width, reserve_bits=scratch.require_bits
            ).cuts[0]
        assert fallback.call_count == 1
        assert cut.physical_chunk == (
            (15 * source_h - 5 * (source_h & 1)) >> position
        ) & ((1 << width) - 1)

        def refuse(_bits: int) -> NoReturn:
            raise BlockContextBudgetExceeded("source span budget")

        with patch.object(owner, "_one_tick_binary_motif", side_effect=AssertionError):
            with pytest.raises(BlockContextBudgetExceeded, match="source span budget"):
                morphism.dyadic_borrow_frontier(
                    (position,), chunk_width=width, reserve_bits=refuse
                )

        object.__setattr__(morphism, "floor_correction", morphism.floor_correction + 1)
        with pytest.raises(ValueError, match="source owner"):
            morphism.dyadic_borrow_frontier(
                (position,), chunk_width=width, reserve_bits=scratch.require_bits
            )


@pytest.mark.parametrize("inlet", range(15))
def test_each_physical_multiplication_inlet_selects_the_exact_cut(inlet: int) -> None:
    width, position = 48, 8
    low = (inlet * (1 << position) + 14) // 15
    source_h = (_source(3, width, position) & ~((1 << position) - 1)) | low
    assert 15 * low >> position == inlet
    with _issued(source_h) as (morphism, scratch):
        frontier = morphism.dyadic_borrow_frontier(
            (position,), chunk_width=width, reserve_bits=scratch.require_bits
        )
        cut = frontier.cuts[0]
        correction = 5 * (source_h & 1)
        mask = (1 << width) - 1
        assert cut.raw_chunk == (15 * source_h >> position) & mask
        assert cut.correction_chunk == (correction >> position) & mask
        assert cut.physical_chunk == ((15 * source_h - correction) >> position) & mask
        low_mask = (1 << position) - 1
        high_mask = (1 << (position + width)) - 1
        assert cut.borrow_in == int(
            (15 * source_h & low_mask) < (correction & low_mask)
        )
        assert cut.borrow_out == int(
            (15 * source_h & high_mask) < (correction & high_mask)
        )


def test_binary_motif_must_fit_physical_source_width() -> None:
    width, position = 48, 5
    source_h = _source(1, width, position) ^ (1 << (position + width))
    with _issued(source_h) as (morphism, scratch):
        with patch.object(
            owner,
            "compute_dyadic_borrow_frontier",
            wraps=dyadic_borrow_frontier,
        ) as fallback:
            cut = morphism.dyadic_borrow_frontier(
                (position,), chunk_width=width, reserve_bits=scratch.require_bits
            ).cuts[0]
        assert fallback.call_count == 1
        assert cut.raw_chunk == (15 * source_h >> position) & ((1 << width) - 1)


@pytest.mark.parametrize("broken_motif", (False, True))
def test_source_mutation_during_reservation_refuses_before_probe(
    broken_motif: bool,
) -> None:
    width, position = 48, 5
    source_h = _source(5, width, position)
    if broken_motif:
        source_h ^= 1 << (position + 17)
    with _issued(source_h) as (morphism, _scratch):

        def mutate(_bits: int) -> None:
            object.__setattr__(morphism, "floor_correction", 2)

        with patch.object(owner, "_one_tick_binary_motif", side_effect=AssertionError):
            with pytest.raises(ValueError, match="source owner"):
                morphism.dyadic_borrow_frontier(
                    (position,), chunk_width=width, reserve_bits=mutate
                )


@pytest.mark.parametrize("width", (1, 7))
def test_borrow_rejects_source_mutation_during_reservation(width: int) -> None:
    with _issued(7) as (morphism, _scratch):
        assert morphism.ticks == 1

        def mutate(_bits: int) -> None:
            object.__setattr__(
                morphism, "floor_correction", morphism.floor_correction + 1
            )

        with patch.object(
            owner,
            "compute_dyadic_borrow_frontier",
            wraps=dyadic_borrow_frontier,
        ) as fallback:
            with pytest.raises(ValueError, match="source owner"):
                morphism.dyadic_borrow_frontier(
                    (0,), chunk_width=width, reserve_bits=mutate
                )
        assert fallback.call_count == int(width > morphism.ticks)


def test_laurent_projection_rejects_endpoint_mutation_during_reservation() -> None:
    with _issued(8) as (morphism, _scratch):

        def mutate(_bits: int) -> None:
            object.__setattr__(morphism, "endpoint", 17)

        with pytest.raises(ValueError, match="source owner"):
            morphism.next_laurent_carry_projection(2, reserve_bits=mutate)


def test_physical_integer_and_fractional_guards_remain_distinct() -> None:
    with _issued(8) as (morphism, scratch):
        assert (morphism.source, morphism.integer_source) == (7, 8)
        assert morphism.endpoint == 11
        result = certify_finite_safety(
            morphism.source, Fraction(1, 3), 2, reserve_bits=scratch.require_bits
        )
        assert result["first_unsafe_tick"] == 2
        assert result["integer_endpoint"] == 11


def test_physical_borrow_span_checks_ledger_and_source() -> None:
    with _issued(7) as (morphism, scratch):
        with patch.object(
            morphism.__class__, "dyadic_borrow_frontier", side_effect=AssertionError
        ):
            with pytest.raises(ValueError, match="ledger boundary"):
                morphism.physical_borrow_span(
                    0, (0,), chunk_width=8, reserve_bits=scratch.require_bits
                )
        span = morphism.physical_borrow_span(
            1, (0,), chunk_width=8, reserve_bits=scratch.require_bits
        )
        assert (span.endpoint, span.balance, span.minimum) == (10, 0, -1)
        assert span.frontier.cuts[0].physical_chunk == 100
        object.__setattr__(morphism, "floor_correction", morphism.floor_correction + 1)
        with pytest.raises(ValueError, match="source owner"):
            morphism.physical_borrow_span(
                1, (0,), chunk_width=8, reserve_bits=scratch.require_bits
            )


def test_blank_prefix_checks_ledger_before_demanding_borrow() -> None:
    from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm

    result = AntihydraArithmeticTerm(9, shared_cache=False).result()
    assert (
        result.physical_borrow_span((9,), chunk_width=3).frontier.cuts[0].borrow_out
        == 1
    )
    with pytest.raises(ValueError, match="4096"):
        result.physical_borrow_span((4095,), chunk_width=2)
    with patch.object(
        X15CarryMorphism, "dyadic_borrow_frontier", side_effect=AssertionError
    ):
        object.__setattr__(result, "balance", result.balance + 1)
        with pytest.raises(ValueError):
            result.physical_borrow_span((9,), chunk_width=3)


def test_blank_prefix_carries_share_the_signed_cut() -> None:
    from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm

    result = AntihydraArithmeticTerm(9, shared_cache=False).result()
    with patch.object(
        owner,
        "compute_dyadic_borrow_frontier",
        wraps=dyadic_borrow_frontier,
    ) as compute:
        span = result.physical_borrow_span((9,), chunk_width=3, with_carries=True)
        assert compute.call_count == 1
        assert span.raw_carries is not None and span.correction_carries is not None
        assert tuple(c.carry for c in span.raw_carries.cuts) == (2, 6)
        assert tuple(c.carry for c in span.correction_carries.cuts) == (3, 4)
        with pytest.raises(ValueError, match="outlet"):
            result.physical_borrow_span((4091,), chunk_width=3, with_carries=True)
        assert compute.call_count == 1


def test_physical_ports_revalidate_after_workspace_reservation() -> None:
    with _issued(8) as (morphism, scratch):

        def mutate(bits: int) -> None:
            scratch.require_bits(bits)
            object.__setattr__(morphism, "endpoint", morphism.endpoint + 1)

        with pytest.raises(ValueError, match="issued|altered"):
            morphism.physical_borrow_span(
                0, (1,), chunk_width=2, with_carries=True, reserve_bits=mutate
            )


def test_blank_physical_span_is_scaled_not_binary_point() -> None:
    from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm

    term = AntihydraArithmeticTerm(3, shared_cache=False)
    result = term.result()
    span = result.physical_borrow_span((0,), chunk_width=4)
    assert result.h == 27 and term.digit(0) == 1
    assert span.frontier.cuts[0].physical_chunk == 8
    assert span.frontier.cuts[0].physical_chunk == (10**3 * result.h) % 16
    interval = result.finite_safety_guard().admitted_interval
    assert interval is not None and interval.empty
