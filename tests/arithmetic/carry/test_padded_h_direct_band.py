"""Direct physical bands from an issued normalized five-H root."""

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
from tests.support.reflected_staircase import literal_five_band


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
    word = (
        "512966670"
        + "3" * 25
        + "2970" * 20
        + "202"
        + "1" * 25
        + ("7" + "33516483" * 50)[::-1]
    )
    seed = int(word[::-1])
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
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0
