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
    for blocks, seam in ((24, ""), (50, ""), (23, "202"), (20, "202")):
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
                if blocks == 20:
                    assert (
                        owner.resource_ledger.counters[
                            REFLECTED_H_PRIMITIVE_TRANSITIONS
                        ]
                        - before_cells
                        == 80
                    )
                after = owner.resource_ledger.counters[
                    REFLECTED_STRIP_CONTACT_SOURCE_DIGITS
                ]
                assert after - before == 9 + 25 + 4 * min(blocks, 24) + (
                    15 if blocks == 20 else len(seam)
                )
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
        _mover_source(20, "000"),
        _mover_source(20, "202", bad_high=True),
        _mover_source(23),
        _mover_source(50, bad_high=True),
        _mover_source(23, "502"),
        _mover_source(23, "200"),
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


def test_six_phase_ordered_source_reissues_supply_without_endpoint() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import padded_edge, wake_cone_return

    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    demand = LucasPhaseDemand(36, required=2, forbidden=8)
    seed = _mover_source(20, "202")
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
        patch.object(
            FiveReverseTerm, "materialize", side_effect=AssertionError("endpoint")
        ),
        FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=8192) as owner,
    ):
        packets: list[list[tuple[int, int, int, int]]] = []
        pending: list[tuple[int, int, int, int]] = []
        original_cell = padded_edge.five_padded_cell
        original_bump = owner.resource_ledger.bump

        def capture_cell(left: int, middle: int, digit: int) -> int:
            output = original_cell(left, middle, digit)
            pending.append((left, middle, digit, output))
            return output

        def capture_work(counter: str, amount: int = 1) -> None:
            if counter == REFLECTED_H_PRIMITIVE_TRANSITIONS:
                assert amount == len(pending)
                packets.append(pending.copy())
                pending.clear()
            original_bump(counter, amount)

        with (
            patch.object(
                wake_cone_return, "five_padded_cell", side_effect=capture_cell
            ),
            patch.object(owner.resource_ledger, "bump", side_effect=capture_work),
        ):
            assert (
                owner.selected_pair_width(demand, WidthChannel.WIDTH).residue_mod9
                is not None
            )
        assert len(packets) == len(padded_edge.FIVE_PADDED_EDGE_PHASES)
        current = seed
        for phase, packet in enumerate(packets):
            physical = [int(digit) for digit in str(current)[::-1]]
            edge = list(padded_edge.FIVE_PADDED_EDGE_PHASES[phase])
            assert physical[: len(edge)] == edge
            cursor = len(edge)
            assert physical[cursor : cursor + 25] == [3] * 25
            cursor += 25
            mover = list(padded_edge.FIVE_PADDED_MOVER)
            while physical[cursor : cursor + len(mover)] == mover:
                cursor += len(mover)
            assert [cell[2] for cell in packet] == physical[
                cursor : cursor + len(packet)
            ]
            left, middle = 7, 0
            for observed_left, observed_middle, digit, output in packet:
                assert (observed_left, observed_middle) == (left, middle)
                first_stage = 5 * (middle % 2) + digit // 2
                carried = 5 * (left % 2) + middle // 2
                assert output == 5 * (first_stage % 2) + carried // 2
                left, middle = middle, digit
            current = 5 * int(str(current)[::-1])
            current = 5 * int(str(current)[::-1])
    with (
        patch.dict(os.environ, env),
        patch.object(
            wake_cone_return,
            "five_padded_cell",
            side_effect=AssertionError("unfunded source stencil"),
        ),
        FiveReverseTerm(
            seed, 0, max_steps=48, max_state_bits=seed.bit_length()
        ) as owner,
    ):
        assert (
            owner.selected_pair_width(demand, WidthChannel.WIDTH).residue_mod9 is None
        )
