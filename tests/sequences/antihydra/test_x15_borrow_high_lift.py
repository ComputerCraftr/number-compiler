"""Source-owned dyadic cut with a high physical source lift."""

import pytest

from number_compiler.hashlife.execution.dyadic_return_actions import append_source
from number_compiler.hashlife.execution.dyadic_return_records import (
    DyadicReturnSourceRecord,
)
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_x15_source_morphism as x15_module
from number_compiler.sequences.antihydra.arithmetic_images import (
    AntihydraArithmeticImageWorkspace,
)
from number_compiler.sequences.antihydra.mahler_carry_quotient import (
    issued_weighted_carry,
)


def test_borrow_prefix_retains_high_source_and_reservation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    workspace = AntihydraArithmeticImageWorkspace(ledger, 4, shared_cache=False)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "x15-high-lift-test")
    try:
        source_id = append_source(
            workspace,
            DyadicReturnSourceRecord(7, 4, 1 << 2044, None, None, None, 0, True),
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
            morphism = carry.x15_morphism(reserve_bits=scratch.require_bits)
            source_h = 7 + (1 << 2048)
            assert morphism.integer_source == source_h
            reserved: list[int] = []

            def no_full_product(*_args: object, **_kwargs: object) -> None:
                raise AssertionError("the guarded prefix must reuse its single product")

            monkeypatch.setattr(
                x15_module, "compute_dyadic_borrow_frontier", no_full_product
            )
            frontier = morphism.dyadic_borrow_frontier(
                (0,), chunk_width=3, reserve_bits=reserved.append
            )
            cut = frontier.cuts[0]
            assert cut.raw_chunk == (15**4 * source_h) % 8
            assert cut.correction_chunk == cut.raw_chunk
            assert cut.physical_chunk == cut.borrow_in == cut.borrow_out == 0
            assert reserved == [
                8
                * (
                    3
                    + source_h.bit_length()
                    + morphism.floor_correction.bit_length()
                    + (2 * cut.width + 96)
                    + 96
                )
            ]
    finally:
        workspace.dispose()
