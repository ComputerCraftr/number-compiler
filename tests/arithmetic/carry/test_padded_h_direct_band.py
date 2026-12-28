"""Direct physical bands from an issued normalized five-H root."""

from collections.abc import Callable
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.carry.padded_h_port_events import PaddedHFinalPortDemand
from number_compiler.arithmetic.carry.padded_h_selected_band import (
    issued_five_direct_band,
    issued_five_h_band,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_carry as carry_keys
from tests.support.reflected_staircase import five_wake_twins, literal_five_band


@pytest.mark.parametrize("generation", (3, 4, 12, 13))
def test_direct_five_band_reads_exact_normalized_root(generation: int) -> None:
    seed = 123456789
    ledger = ResourceLedger()
    owner = ledger.register("direct-five-band", "workspace")
    try:
        with patch.object(
            PaddedHFinalPortDemand,
            "capture",
            side_effect=AssertionError("band cannot capture ports"),
        ):
            result = issued_five_direct_band(
                seed,
                generation,
                4,
                16,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                max_projection_work=None,
            )
        assert result.digits == literal_five_band(seed, generation, 4, 16)
        assert result.work >= 16
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


def test_direct_five_band_reduces_real_twin_projection_work() -> None:
    seed, _ = five_wake_twins()
    results: list[tuple[tuple[int, ...], int, int]] = []
    for direct in (False, True):
        ledger = ResourceLedger()
        owner = ledger.register("direct-five-comparison", "workspace")
        try:
            action = issued_five_direct_band if direct else issued_five_h_band
            band = action(
                seed,
                12,
                114,
                21,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=8192,
                max_projection_work=None,
            )
            results.append(
                (
                    band.digits,
                    band.work,
                    ledger.counters[carry_keys.REFLECTED_H_PRIMITIVE_TRANSITIONS],
                )
            )
            assert ledger.account_usage(owner) == (0, 0)
        finally:
            ledger.mark_disposed(owner)
        assert ledger.nodes == ledger.entries == 0
    assert results[0][0] == results[1][0] == literal_five_band(seed, 12, 114, 21)
    assert results[1][1] < results[0][1]
    assert results[1][2] == results[0][2]


def test_direct_five_band_preflights_work_and_state_before_h() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("direct-five-refusal", "workspace")
    try:
        with patch(
            "number_compiler.arithmetic.carry.padded_h_selected_band.padded_h_execute_slp",
            side_effect=AssertionError("H must not run"),
        ):
            with pytest.raises(BlockContextBudgetExceeded, match="work budget"):
                issued_five_direct_band(
                    57,
                    13,
                    0,
                    6,
                    ledger=ledger,
                    scratch_owner=owner,
                    max_state_bits=512,
                    max_projection_work=5,
                )
            with pytest.raises(BlockContextBudgetExceeded, match="state-bit budget"):
                issued_five_direct_band(
                    57,
                    13,
                    0,
                    513,
                    ledger=ledger,
                    scratch_owner=owner,
                    max_state_bits=512,
                    max_projection_work=1000,
                )
            with pytest.raises(BlockContextBudgetExceeded, match="state-bit budget"):
                issued_five_direct_band(
                    57,
                    13,
                    0,
                    513,
                    ledger=ledger,
                    scratch_owner=owner,
                    max_state_bits=512,
                    max_projection_work=1000,
                    on_digit=lambda _digit: (_ for _ in ()).throw(
                        AssertionError("unfunded digit visitor executed")
                    ),
                )
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    "cells",
    ((0,), (99, 1), (20, 19), (99, 20), (99, 99, 19)),
)
def test_indexed_h_source_exact_carries_width_and_budget(
    cells: tuple[int, ...],
) -> None:
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.arithmetic.carry.padded_h_indexed_decimal import (
        issued_five_decimal_band,
    )

    ledger = ResourceLedger()
    owner = ledger.register("five-indexed-cell-control", "workspace")
    arena = LedgerSLPArena(ledger, "five-indexed-cell-source", "workspace")
    try:
        if cells == (99, 99, 19):
            root = arena.concat(arena.repeat(arena.terminal(99), 2), arena.terminal(19))
        else:
            root = arena.word(cells)
        value = sum(cell * 100**index for index, cell in enumerate(cells))
        physical = str(5 * value)[::-1]
        count = len(cells) * 2 + 3
        expected = tuple(
            int(physical[i]) if i < len(physical) else 0 for i in range(count)
        )
        observed, work = issued_five_decimal_band(
            arena, root, 0, count, ledger=ledger, scratch_owner=owner, max_work=10000
        )
        assert observed == expected
        assert issued_five_decimal_band(
            arena, root, 0, count, ledger=ledger, scratch_owner=owner, max_work=work
        ) == (expected, work)
        charges = 0

        def charged() -> None:
            nonlocal charges
            charges += 1

        with pytest.raises(BlockContextBudgetExceeded, match="work budget"):
            issued_five_decimal_band(
                arena,
                root,
                0,
                count,
                ledger=ledger,
                scratch_owner=owner,
                max_work=work - 1,
                on_work=charged,
            )
        assert charges == work - 1
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


def test_indexed_h_source_refuses_noncanonical_high_cell() -> None:
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.arithmetic.carry.padded_h_indexed_decimal import (
        issued_five_decimal_band,
    )

    ledger = ResourceLedger()
    owner = ledger.register("five-indexed-bad-high-control", "workspace")
    arena = LedgerSLPArena(ledger, "five-indexed-bad-high", "workspace")
    try:
        root = arena.word((7, 0))
        with pytest.raises(ValueError, match="not high-normalized"):
            issued_five_decimal_band(
                arena, root, 0, 4, ledger=ledger, scratch_owner=owner, max_work=1000
            )
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


def test_direct_five_band_visits_only_the_requested_prefix() -> None:
    seed = 123456789
    ledger = ResourceLedger()
    owner = ledger.register("progressive-five-band", "workspace")
    try:
        full = issued_five_direct_band(
            seed,
            12,
            4,
            16,
            ledger=ledger,
            scratch_owner=owner,
            max_state_bits=512,
            max_projection_work=100000,
        )
        seen: list[int] = []

        def visit(digit: int) -> bool:
            seen.append(digit)
            return len(seen) < 3

        partial = issued_five_direct_band(
            seed,
            12,
            4,
            16,
            ledger=ledger,
            scratch_owner=owner,
            max_state_bits=512,
            max_projection_work=100000,
            on_digit=visit,
        )
        assert partial.digits == () and partial.streamed and partial.visited == 3
        assert tuple(seen) == full.digits[:3]
        assert partial.work < full.work
        assert ledger.account_usage(owner) == (0, 0)
        seen.clear()
        exact = issued_five_direct_band(
            seed,
            12,
            4,
            16,
            ledger=ledger,
            scratch_owner=owner,
            max_state_bits=512,
            max_projection_work=partial.work,
            on_digit=visit,
        )
        assert exact == partial
        seen.clear()
        with pytest.raises(BlockContextBudgetExceeded, match="work budget"):
            issued_five_direct_band(
                seed,
                12,
                4,
                16,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                max_projection_work=partial.work - 1,
                on_digit=visit,
            )
        assert ledger.account_usage(owner) == (0, 0)

        def invalid_visit(_digit: int) -> int:
            return 1

        with pytest.raises(ValueError, match="non-boolean"):
            issued_five_direct_band(
                seed,
                12,
                4,
                16,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                max_projection_work=100000,
                on_digit=cast(Callable[[int], bool], invalid_visit),
            )
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0
