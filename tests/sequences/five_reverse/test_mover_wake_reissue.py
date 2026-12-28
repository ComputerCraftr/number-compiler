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
        if damage == "empty":
            return replace(issued, visited=0)
        if damage == "short":
            return replace(issued, visited=issued.visited - 1)
        if damage == "long":
            return replace(issued, visited=issued.visited + 1)
        if damage == "nondigit":
            return replace(issued, digits=(10,))
        return replace(issued, digits=(True,))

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


@pytest.mark.parametrize(("ticks", "expected_count"), [(42, 27), (48, 33)])
def test_reissue_checks_only_its_funded_physical_band_on_col129_twins(
    ticks: int, expected_count: int
) -> None:
    from tests.support.reflected_staircase import five_wake_twins, literal_five_band

    seeds = five_wake_twins()
    assert seeds[0] % 10**129 == seeds[1] % 10**129
    assert (seeds[0] // 10**129) % 10 == 1
    assert (seeds[1] // 10**129) % 10 == 2
    observed: list[tuple[int, ...]] = []
    for seed in seeds:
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
            selected = owner.selected_pair_width(
                LucasPhaseDemand(ticks, required=2, forbidden=8), WidthChannel.WIDTH
            )
            assert selected.residue_mod9 is None
            assert issue.call_count == 1
            call = issue.call_args
            assert call.args[:4] == (seed, 12, 98, expected_count)
            assert call.kwargs["work_meter"].used > 0
            assert owner.resource_ledger.counters[FIVE_REVERSE_MOVER_REISSUE_WORK] > 0
        observed.append(literal_five_band(seed, 12, 98, expected_count))
    assert observed[0][:17] == observed[1][:17]
    assert observed[0][17] == 4  # Expected supplier digit is 9 at physical column 115.
    if ticks == 42:
        assert observed[0] == observed[1]  # Column 129 was not demanded.
    else:
        assert observed[0][:31] == observed[1][:31]
        assert observed[0][31:] != observed[1][31:]


def test_reissue_rejects_fabricated_echo_after_a_supplier_mismatch() -> None:
    issuer = cast(
        Callable[..., padded_h_selected_band.IssuedFiveBand],
        padded_h_selected_band.issued_five_direct_band,
    )

    def changed(
        *args: object, **kwargs: object
    ) -> padded_h_selected_band.IssuedFiveBand:
        issued = issuer(*args, **kwargs)
        return replace(issued, digits=(*issued.digits[:-1], True))

    with (
        patch.dict(os.environ, _ENV),
        patch.object(padded_h_selected_band, "issued_five_direct_band", changed),
        FiveReverseTerm(
            mover_reissue_seed(good=False), 0, max_steps=48, max_state_bits=8192
        ) as owner,
    ):
        with pytest.raises(ValueError, match="reissue returned wrong extent"):
            owner.selected_pair_width(
                LucasPhaseDemand(36, required=2, forbidden=8), WidthChannel.WIDTH
            )
        assert owner.resource_ledger.counters[FIVE_REVERSE_MOVER_REISSUE_WORK] > 0


def test_reissue_rejects_issuer_that_skips_the_progressive_callback() -> None:
    issuer = cast(
        Callable[..., padded_h_selected_band.IssuedFiveBand],
        padded_h_selected_band.issued_five_direct_band,
    )

    def bypass(
        *args: object, **kwargs: object
    ) -> padded_h_selected_band.IssuedFiveBand:
        kwargs.pop("on_digit")
        return issuer(*args, **kwargs)

    with (
        patch.dict(os.environ, _ENV),
        patch.object(padded_h_selected_band, "issued_five_direct_band", bypass),
        FiveReverseTerm(
            mover_reissue_seed(), 0, max_steps=48, max_state_bits=8192
        ) as owner,
    ):
        with pytest.raises(ValueError, match="reissue returned wrong extent"):
            owner.selected_pair_width(
                LucasPhaseDemand(36, required=2, forbidden=8), WidthChannel.WIDTH
            )
        assert owner.resource_ledger.counters[FIVE_REVERSE_MOVER_REISSUE_WORK] > 0


def test_rejected_mover_stops_physical_projection_with_less_charged_work() -> None:
    from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
    from number_compiler.resources.ledger import ResourceLedger
    from tests.support.reflected_staircase import five_wake_twins

    seed, _ = five_wake_twins()
    ledger = ResourceLedger()
    scratch = ledger.register("full-mover-comparison", "workspace")
    full_meter = HWorkMeter(100000)
    try:
        full = padded_h_selected_band.issued_five_direct_band(
            seed,
            12,
            98,
            33,
            ledger=ledger,
            scratch_owner=scratch,
            max_state_bits=8192,
            max_projection_work=100000,
            work_meter=full_meter,
        )
        full_meter.charge(len(full.digits))
        assert ledger.account_usage(scratch) == (0, 0)
    finally:
        ledger.mark_disposed(scratch)
    with (
        patch.dict(os.environ, _ENV),
        patch.object(
            padded_h_selected_band,
            "issued_five_direct_band",
            wraps=padded_h_selected_band.issued_five_direct_band,
        ) as issue,
        FiveReverseTerm(seed, 0, max_steps=60, max_state_bits=8192) as owner,
    ):
        before = owner.resource_ledger.entries, owner.resource_ledger.nodes
        result = owner.selected_pair_width(
            LucasPhaseDemand(48, required=2, forbidden=8), WidthChannel.WIDTH
        )
        assert result.residue_mod9 is None and issue.call_count == 1
        assert issue.call_args.kwargs["work_meter"].used < full_meter.used
        assert (owner.resource_ledger.entries, owner.resource_ledger.nodes) == before


@pytest.mark.parametrize(
    ("good", "cap", "expected"),
    [
        (True, 43935, "budget"),
        (True, 43936, "admitted"),
        (False, 43593, "budget"),
        (False, 43594, "unavailable"),
        (False, 43978, "unavailable"),
    ],
)
def test_progressive_reissue_preserves_or_improves_incumbent_exact_caps(
    good: bool, cap: int, expected: str
) -> None:
    demand = LucasPhaseDemand(36, required=2, forbidden=8)
    with (
        patch.dict(os.environ, _ENV),
        FiveReverseTerm(
            mover_reissue_seed(good=good), 0, max_steps=48, max_state_bits=8192
        ) as owner,
    ):
        adapter = cast(
            FiveReverseSourceAdapter, private_test_attribute(owner, "_adapter")
        )
        scratch = cast(int, private_test_attribute(owner, "_scratch_owner"))
        if expected == "budget":
            with pytest.raises(BlockContextBudgetExceeded):
                selected_initial_wake_cone_width(
                    adapter, scratch, demand, WidthChannel.WIDTH, cap
                )
        else:
            result = selected_initial_wake_cone_width(
                adapter, scratch, demand, WidthChannel.WIDTH, cap
            )
            if expected == "unavailable":
                assert result is None or result.residue_mod9 is None
            else:
                assert result is not None and result.residue_mod9 == 5


def test_reissue_rejects_invalid_streamed_digit() -> None:
    issuer = cast(
        Callable[..., padded_h_selected_band.IssuedFiveBand],
        padded_h_selected_band.issued_five_direct_band,
    )

    def changed(
        *args: object, **kwargs: object
    ) -> padded_h_selected_band.IssuedFiveBand:
        visit = cast(Callable[[int], bool], kwargs["on_digit"])

        def corrupted(_digit: int) -> bool:
            return visit(True)

        kwargs["on_digit"] = corrupted
        return issuer(*args, **kwargs)

    with (
        patch.dict(os.environ, _ENV),
        patch.object(padded_h_selected_band, "issued_five_direct_band", changed),
        FiveReverseTerm(
            mover_reissue_seed(), 0, max_steps=48, max_state_bits=8192
        ) as owner,
    ):
        with pytest.raises(ValueError, match="reissue returned invalid digit"):
            owner.selected_pair_width(
                LucasPhaseDemand(36, required=2, forbidden=8), WidthChannel.WIDTH
            )
        assert owner.resource_ledger.counters[FIVE_REVERSE_MOVER_REISSUE_WORK] > 0


@pytest.mark.parametrize("ticks", (36, 40))
def test_successful_stream_has_exact_incumbent_work(ticks: int) -> None:
    from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
    from number_compiler.resources.ledger import ResourceLedger

    seed = mover_reissue_seed()
    count = 24 + 2 * (ticks // 2 - 17) + 1
    ledger = ResourceLedger()
    scratch = ledger.register("full-success-baseline", "workspace")
    full_meter = HWorkMeter(100000)
    try:
        full = padded_h_selected_band.issued_five_direct_band(
            seed,
            12,
            86,
            count,
            ledger=ledger,
            scratch_owner=scratch,
            max_state_bits=8192,
            max_projection_work=100000,
            work_meter=full_meter,
        )
        full_meter.charge(len(full.digits))
        assert ledger.account_usage(scratch) == (0, 0)
    finally:
        ledger.mark_disposed(scratch)
    with (
        patch.dict(os.environ, _ENV),
        patch.object(
            padded_h_selected_band,
            "issued_five_direct_band",
            wraps=padded_h_selected_band.issued_five_direct_band,
        ) as issue,
        FiveReverseTerm(seed, 0, max_steps=60, max_state_bits=8192) as owner,
    ):
        result = owner.selected_pair_width(
            LucasPhaseDemand(ticks, required=2, forbidden=8), WidthChannel.WIDTH
        )
        assert result.residue_mod9 == 5 and issue.call_count == 1
        assert issue.call_args.kwargs["work_meter"].used == full_meter.used
