"""Source-authenticated mover supply and guarded fallback controls."""

from dataclasses import replace
from unittest.mock import patch

import pytest

from number_compiler.resources.metric_keys.arithmetic_carry import (
    REFLECTED_H_PRIMITIVE_TRANSITIONS,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from tests.support.five_reverse_physical import physical_widths


def _mover_source(blocks: int, seam: str = "", *, bad_high: bool = False) -> int:
    low = "512966670" + "3" * 25 + "2970" * blocks + seam + "1" * 25
    head = "7" + "33516483" * 50
    if bad_high:
        head = head[:10] + str((int(head[10]) + 1) % 10) + head[11:]
    return int((low + head[::-1])[::-1])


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

    demand = LucasPhaseDemand(36, required=2, forbidden=8)
    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    for blocks, seam in (
        (24, ""),
        (50, ""),
        (23, "202"),
        (20, "202"),
        (18, "000"),
        (18, "202"),
        (18, "502"),
    ):
        seed = _mover_source(blocks, seam)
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
                FiveReverseTerm, "_next", side_effect=AssertionError("chronology")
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
                before_cells = owner.resource_ledger.counters.get(
                    REFLECTED_H_PRIMITIVE_TRANSITIONS, 0
                )
                selected = owner.selected_pair_width(demand, channel)
                assert (
                    owner.resource_ledger.counters.get(
                        REFLECTED_H_PRIMITIVE_TRANSITIONS, 0
                    )
                    == before_cells
                )
                after = owner.resource_ledger.counters[
                    REFLECTED_STRIP_CONTACT_SOURCE_DIGITS
                ]
                assert after - before == 9 + 25 + 4 * min(blocks, 24)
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
        FiveReverseTerm(
            _mover_source(24), 0, max_steps=48, max_state_bits=8192
        ) as owner,
    ):
        assert (
            owner.selected_pair_width(demand, WidthChannel.WIDTH).residue_mod9 is None
        )
    for rejected in (
        _mover_source(17, "202"),
        _mover_source(20, "202", bad_high=True),
        _mover_source(50, bad_high=True),
        _mover_source(23, "202", bad_high=True),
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


def test_funded_widths_preserve_offsets_and_selected_tick_weights() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return

    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    for pairs in (15, 18, 19, 24):
        seed = _mover_source(pairs, "000")
        widths = physical_widths(seed, 2 * pairs)
        with (
            patch.dict(os.environ, env),
            patch.object(
                wake_cone_return,
                "padded_h_execute_slp",
                side_effect=AssertionError("full H endpoint"),
            ),
            patch.object(
                FiveReverseTerm, "_next", side_effect=AssertionError("chronology")
            ),
            FiveReverseTerm(
                seed, 0, max_steps=2 * (pairs + 6), max_state_bits=8192
            ) as owner,
        ):
            for required, forbidden in ((0, 0), (2, 4), (4, 2)):
                demand = LucasPhaseDemand(
                    2 * pairs, required=required, forbidden=forbidden
                )
                for channel in WidthChannel:
                    expected = (
                        sum(
                            channel.select(widths[i + 1] - widths[i])
                            for i in range(2 * pairs)
                            if demand.contains(i)
                        )
                        % 9
                    )
                    assert (
                        owner.selected_pair_width(demand, channel).residue_mod9
                        == expected
                    )


def test_mover_reuses_source_high_and_rejects_changed_prefix() -> None:
    import os
    from collections.abc import Callable
    from typing import cast

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        SelectedWidth,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return

    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    seed = _mover_source(18, "000")
    demand = LucasPhaseDemand(36)
    widths = physical_widths(seed, 36)
    name = "_select_verified_wake_cone_pair_width"
    with (
        patch.dict(os.environ, env),
        patch.object(
            wake_cone_return, "divmod", wraps=divmod, create=True
        ) as divisions,
        patch.object(
            wake_cone_return, name, wraps=getattr(wake_cone_return, name)
        ) as select,
        FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=8192) as owner,
    ):
        result = owner.selected_pair_width(demand, WidthChannel.WIDTH)
        assert result.residue_mod9 == (widths[-1] - widths[0]) % 9
        assert select.call_count == 1
        assert select.call_args.kwargs["acquired_high"] is not None
        # One acquisition of the funded high source, plus one lap division;
        # there is no second per-digit high-halo division in the selector.
        assert divisions.call_count == 2 * 18 + 4 + 24 + 1

    original = cast("Callable[..., SelectedWidth]", getattr(wake_cone_return, name))

    def corrupt(*args: object, **kwargs: object) -> SelectedWidth:
        acquired = cast(tuple[int, ...] | None, kwargs.get("acquired_high"))
        assert acquired is not None and len(acquired) >= 2
        kwargs["acquired_high"] = (acquired[0], (acquired[1] + 1) % 10, *acquired[2:])
        return original(*args, **kwargs)

    with (
        patch.dict(os.environ, env),
        patch.object(wake_cone_return, name, side_effect=corrupt),
        FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=8192) as owner,
    ):
        with pytest.raises(ValueError, match="acquired high source changed"):
            owner.selected_pair_width(demand, WidthChannel.WIDTH)


def test_reused_high_reservation_obeys_node_cap() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )

    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    seed = _mover_source(18, "000")
    demand = LucasPhaseDemand(36)
    with (
        patch.dict(os.environ, env),
        FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=8192) as owner,
    ):
        assert (
            owner.selected_pair_width(demand, WidthChannel.WIDTH).residue_mod9
            is not None
        )
        peak = owner.resource_ledger.peak_nodes
        assert owner.resource_ledger.nodes == 0
    for cap, admitted in ((peak, True), (peak - 1, False)):
        with (
            patch.dict(os.environ, env),
            FiveReverseTerm(
                seed, 0, max_steps=48, max_state_bits=8192, max_context_nodes=cap
            ) as owner,
        ):
            result = owner.selected_pair_width(demand, WidthChannel.WIDTH)
            assert (result.residue_mod9 is not None) is admitted
            assert owner.resource_ledger.nodes == 0
