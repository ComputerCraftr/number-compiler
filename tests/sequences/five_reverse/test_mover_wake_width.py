"""Source-authenticated mover supply and guarded fallback controls."""

from dataclasses import replace
from unittest.mock import patch

import pytest

from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from tests.support.five_reverse_physical import physical_widths


def test_actual_mover_supply_issues_funded_periodic_widths() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.resources.metric_keys.arithmetic_automata import (
        REFLECTED_STRIP_CONTACT_SOURCE_DIGITS,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return

    def source(blocks: int, seam: str = "", *, bad_high: bool = False) -> int:
        low = "512966670" + "3" * 25 + "2970" * blocks + seam + "1" * 25
        head = "7" + "33516483" * 50
        if bad_high:
            head = head[:10] + str((int(head[10]) + 1) % 10) + head[11:]
        return int((low + head[::-1])[::-1])

    demand = LucasPhaseDemand(36, required=2, forbidden=8)
    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    for blocks, seam in ((24, ""), (50, ""), (23, "202")):
        seed = source(blocks, seam)
        widths = physical_widths(seed, 36)
        with (
            patch.dict(os.environ, env),
            patch.object(
                wake_cone_return,
                "select_mover_wake_width",
                wraps=wake_cone_return.select_mover_wake_width,
            ) as mover,
            patch.object(
                wake_cone_return,
                "padded_h_execute_slp",
                side_effect=AssertionError("full H endpoint"),
            ),
            patch.object(
                FiveReverseTerm, "materialize", side_effect=AssertionError("endpoint")
            ),
            FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=8192) as owner,
        ):
            for channel in WidthChannel:
                before = owner.resource_ledger.counters.get(
                    REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, 0
                )
                selected = owner.selected_pair_width(demand, channel)
                after = owner.resource_ledger.counters[
                    REFLECTED_STRIP_CONTACT_SOURCE_DIGITS
                ]
                assert after - before == 9 + 25 + 4 * min(blocks, 24) + len(seam)
                expected = (
                    sum(
                        channel.select(widths[i + 1] - widths[i])
                        for i in range(36)
                        if demand.contains(i)
                    )
                    % 9
                )
                assert selected.residue_mod9 == expected
                assert selected.physical_admission_digits == len(str(seed))
            assert mover.call_count == 3
    with (
        patch.dict(
            os.environ, {**env, "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "0"}
        ),
        patch.object(
            wake_cone_return,
            "select_mover_wake_width",
            side_effect=AssertionError("disabled mover route"),
        ),
        FiveReverseTerm(source(24), 0, max_steps=48, max_state_bits=8192) as owner,
    ):
        assert (
            owner.selected_pair_width(demand, WidthChannel.WIDTH).residue_mod9 is None
        )
    for rejected in (
        source(23),
        source(50, bad_high=True),
        source(23, "502"),
        source(23, "200"),
        source(23, "202", bad_high=True),
    ):
        with (
            patch.dict(os.environ, env),
            FiveReverseTerm(rejected, 0, max_steps=48, max_state_bits=8192) as owner,
        ):
            assert (
                owner.selected_pair_width(demand, WidthChannel.WIDTH).residue_mod9
                is None
            )


def test_mover_supply_rejects_forged_clearance_and_unfunded_source() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import padded_train, wake_cone_return
    from number_compiler.sequences.five_reverse.source_adapter import (
        FiveReverseSourceAdapter,
    )

    low = "512966670" + "3" * 25 + "2970" * 50 + "1" * 25
    high = "7" + "33516483" * 50
    seed = int((low + high[::-1])[::-1])
    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    original = padded_train.issue_five_padded_train

    def forged(
        adapter: FiveReverseSourceAdapter,
        scratch_owner: int,
        wake_request: tuple[int, int] | None = None,
        *,
        physical_ticks: int | None = None,
        mover_supply: bool = False,
    ) -> object:
        result = original(
            adapter,
            scratch_owner,
            wake_request,
            physical_ticks=physical_ticks,
            mover_supply=mover_supply,
        )
        assert type(result) is padded_train.FiveMoverWake
        return replace(result, clearance=result.clearance + 2)

    with (
        patch.dict(os.environ, env),
        patch.object(padded_train, "issue_five_padded_train", side_effect=forged),
        FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=8192) as owner,
    ):
        with pytest.raises(ValueError, match="mover wake ordered source changed"):
            owner.selected_pair_width(LucasPhaseDemand(36), WidthChannel.WIDTH)

    real = wake_cone_return.selected_initial_wake_cone_width

    def limited(
        adapter: FiveReverseSourceAdapter,
        scratch_owner: int,
        demand: LucasPhaseDemand,
        channel: WidthChannel,
        max_work: int,
    ) -> object:
        return real(adapter, scratch_owner, demand, channel, 1)

    with (
        patch.dict(os.environ, env),
        patch.object(
            wake_cone_return, "selected_initial_wake_cone_width", side_effect=limited
        ),
        patch.object(
            padded_train,
            "issue_five_padded_train",
            side_effect=AssertionError("unfunded scan"),
        ),
        FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=8192) as owner,
    ):
        result = owner.selected_pair_width(LucasPhaseDemand(36), WidthChannel.WIDTH)
        assert result.residue_mod9 is None
