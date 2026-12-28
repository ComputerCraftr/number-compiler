"""Finite source-acquired mover reissue through the real selected-width owner."""

import os
from collections.abc import Callable
from dataclasses import replace
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    WidthChannel,
)
from number_compiler.arithmetic.carry import padded_h_selected_band
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys.five_reverse import (
    FIVE_REVERSE_MOVER_REISSUE_WORK,
)
from number_compiler.sequences.five_reverse.source_adapter import (
    FiveReverseSourceAdapter,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from number_compiler.sequences.five_reverse.wake_cone_return import (
    selected_initial_wake_cone_width,
)
from tests.support.five_reverse_physical import mover_reissue_seed, physical_widths
from tests.support.private_attributes import private_test_attribute

_ENV = {
    "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
    "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
}


@pytest.mark.parametrize("ticks", (36, 40))
def test_source_owned_mover_reissue_reads_only_missing_suffix(ticks: int) -> None:
    seed = mover_reissue_seed()
    demand = LucasPhaseDemand(ticks, required=2, forbidden=8)
    widths = physical_widths(seed, ticks)
    with (
        patch.dict(os.environ, _ENV),
        patch.object(
            padded_h_selected_band,
            "issued_five_direct_band",
            wraps=padded_h_selected_band.issued_five_direct_band,
        ) as issue,
        patch.object(
            FiveReverseTerm, "_next", side_effect=AssertionError("chronology")
        ),
        patch.object(
            FiveReverseTerm, "materialize", side_effect=AssertionError("endpoint")
        ),
        FiveReverseTerm(seed, 0, max_steps=60, max_state_bits=8192) as owner,
    ):
        for channel in WidthChannel:
            selected = owner.selected_pair_width(demand, channel)
            expected = (
                sum(
                    channel.select(widths[i + 1] - widths[i])
                    for i in range(ticks)
                    if demand.contains(i)
                )
                % 9
            )
            assert selected.residue_mod9 == expected
        assert issue.call_count == len(WidthChannel)
        for call in issue.call_args_list:
            assert call.args[:4] == (seed, 12, 86, 24 + 2 * (ticks // 2 - 17) + 1)
            assert call.kwargs["work_meter"].used > 0
        assert owner.resource_ledger.counters[FIVE_REVERSE_MOVER_REISSUE_WORK] > 0


def test_mover_reissue_rejects_source_change_and_charges_failed_graph() -> None:
    demand = LucasPhaseDemand(36, required=2, forbidden=8)
    with (
        patch.dict(os.environ, _ENV),
        FiveReverseTerm(
            mover_reissue_seed(good=False), 0, max_steps=48, max_state_bits=8192
        ) as owner,
    ):
        assert (
            owner.selected_pair_width(demand, WidthChannel.WIDTH).residue_mod9 is None
        )
        assert owner.resource_ledger.counters[FIVE_REVERSE_MOVER_REISSUE_WORK] > 0
    with (
        patch.dict(os.environ, _ENV),
        FiveReverseTerm(
            mover_reissue_seed(), 0, max_steps=48, max_state_bits=8192
        ) as owner,
    ):
        with pytest.raises(BlockContextBudgetExceeded, match="H source work budget"):
            selected_initial_wake_cone_width(
                cast(
                    FiveReverseSourceAdapter, private_test_attribute(owner, "_adapter")
                ),
                cast(int, private_test_attribute(owner, "_scratch_owner")),
                demand,
                WidthChannel.WIDTH,
                40000,
            )
        assert (
            0 < owner.resource_ledger.counters[FIVE_REVERSE_MOVER_REISSUE_WORK] < 40000
        )


@pytest.mark.parametrize("damage", ("empty", "short", "long", "nondigit", "bool"))
def test_mover_reissue_rejects_wrong_extent_and_retains_work(damage: str) -> None:
    demand = LucasPhaseDemand(36, required=2, forbidden=8)
    issuer = cast(
        Callable[..., padded_h_selected_band.IssuedFiveBand],
        padded_h_selected_band.issued_five_direct_band,
    )

    def changed(
        *args: object, **kwargs: object
    ) -> padded_h_selected_band.IssuedFiveBand:
        issued = issuer(*args, **kwargs)
        digits = issued.digits
        if damage == "empty":
            digits = ()
        elif damage == "short":
            digits = digits[:-1]
        elif damage == "long":
            digits = (*digits, 0)
        elif damage == "nondigit":
            digits = (10, *digits[1:])
        else:
            digits = (True, *digits[1:])
        return replace(issued, digits=digits)

    with (
        patch.dict(os.environ, _ENV),
        patch.object(padded_h_selected_band, "issued_five_direct_band", changed),
        FiveReverseTerm(
            mover_reissue_seed(), 0, max_steps=48, max_state_bits=8192
        ) as owner,
    ):
        with pytest.raises(
            ValueError, match="reissue returned (wrong extent|invalid digit)"
        ):
            owner.selected_pair_width(demand, WidthChannel.WIDTH)
        assert owner.resource_ledger.counters[FIVE_REVERSE_MOVER_REISSUE_WORK] > 0
