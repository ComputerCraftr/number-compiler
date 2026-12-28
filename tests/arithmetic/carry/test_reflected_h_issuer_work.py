"""Source-bound H execution and projection share one work budget."""

from collections.abc import Callable
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
from number_compiler.arithmetic.carry.padded_h_selected_band import (
    issued_five_direct_band,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from tests.support.reflected_staircase import literal_five_band


def _read(limit: int) -> tuple[tuple[int, ...], int]:
    ledger = ResourceLedger()
    owner = ledger.register("metered-h-band", "workspace")
    meter = HWorkMeter(limit)
    try:
        with patch(
            "number_compiler.arithmetic.carry.reflected_h_power.periodic_kernels",
            side_effect=AssertionError("metered work must not enter native kernels"),
        ):
            issued = issued_five_direct_band(
                123456789,
                12,
                4,
                9,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                max_projection_work=100000,
                work_meter=meter,
            )
        assert issued.digits == literal_five_band(123456789, 12, 4, 9)
        return issued.digits, meter.used
    finally:
        assert ledger.account_usage(owner) == (0, 0)
        ledger.mark_disposed(owner)
        assert ledger.nodes == ledger.entries == 0


def test_h_meter_caps_whole_execution_and_projection() -> None:
    digits, work = _read(1000000)
    assert _read(work) == (digits, work)
    with pytest.raises(BlockContextBudgetExceeded, match="H source work budget"):
        _read(work - 1)


def test_h_meter_refuses_before_source_preparation() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("metered-h-preflight", "workspace")
    try:
        with patch(
            "number_compiler.arithmetic.carry.reflected_h_power._admit_padded_h_inlet",
            side_effect=AssertionError("unfunded source was read"),
        ):
            meter = HWorkMeter(0)
            with pytest.raises(
                BlockContextBudgetExceeded, match="H source work budget"
            ):
                issued_five_direct_band(
                    123456789,
                    12,
                    0,
                    1,
                    ledger=ledger,
                    scratch_owner=owner,
                    max_state_bits=512,
                    max_projection_work=1000,
                    work_meter=meter,
                )
            assert meter.used == 0
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)


def test_h_meter_charges_actual_temporal_interval_visits() -> None:
    from number_compiler.arithmetic.automata import temporal_cone
    from number_compiler.arithmetic.automata.slp_interval import fold_slp_interval

    visits = 0
    fold = cast(Callable[..., object], fold_slp_interval)

    def checked_fold(*args: object, **kwargs: object) -> object:
        nonlocal visits
        assert callable(kwargs.get("on_visit"))
        observer = cast(Callable[[], None], kwargs["on_visit"])

        def charged() -> None:
            nonlocal visits
            visits += 1
            observer()

        kwargs["on_visit"] = charged
        return fold(*args, **kwargs)

    with patch.object(temporal_cone, "fold_slp_interval", side_effect=checked_fold):
        _read(1000000)
    assert visits == 6


def test_metered_periodic_helper_declines_before_source_walk() -> None:
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.arithmetic.automata.temporal_cone_periodic import (
        advance_periodic_blocks_slp,
    )
    from number_compiler.arithmetic.automata.temporal_cone_scratch import (
        TemporalSquareScratchReservation,
    )
    from number_compiler.resources.ledger import LedgerReservation

    ledger = ResourceLedger()
    owner = ledger.register("metered-periodic-decline", "workspace")
    arena = LedgerSLPArena(ledger, "metered-periodic-source", "workspace")
    try:
        root = arena.word((1, 2, 3))
        with TemporalSquareScratchReservation(
            LedgerReservation(ledger, owner)
        ) as scratch:
            result = advance_periodic_blocks_slp(
                arena,
                root,
                1,
                scratch=scratch,
                pair=lambda a, _b: a,
                tile_from_slp=lambda _arena, node: node,
                publish=lambda _arena, node: node,
                middle=lambda node: node,
                on_work=lambda: (_ for _ in ()).throw(AssertionError("source walk")),
            )
            assert result is None
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0
