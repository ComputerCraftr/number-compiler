"""Source-issued finite H-cone and ordered seam comparison."""

from collections.abc import Callable
from dataclasses import replace
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.carry.reflected_h_power import padded_h_execute_slp
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _seed(*, mutated: bool = False) -> int:
    head = "7" + "33516483" * 23
    if mutated:
        head = head[:10] + str((int(head[10]) + 1) % 10) + head[11:]
    return int(head + "1" * 25 + ("512966670" + "3" * 51)[::-1])


def _physical_widths(value: int, ticks: int) -> list[int]:
    widths = [len(str(value))]
    for _ in range(ticks):
        value = _physical(value, 1)
        widths.append(len(str(value)))
    return widths


def _physical(value: int, ticks: int) -> int:
    for _ in range(ticks):
        value = 5 * int(str(value)[::-1])
    return value


def test_source_issued_cone_compares_both_ordered_seams_without_endpoint() -> None:
    seed = _seed()
    expected = _physical(seed, 12)
    with FiveReverseTerm(seed, 24, max_steps=24, max_state_bits=2048) as owner:
        owner.read_digit_band(0, 9)
        ledger = owner.resource_ledger
        before = ledger.entries, ledger.nodes
        with patch.object(
            FiveReverseTerm, "materialize", side_effect=AssertionError("endpoint")
        ):
            response = owner.checked_wake_cone_comparison(
                horizon_pairs=6, max_work=10000
            )
        assert response is not None
        assert (response.source_generation, response.emitted_generation) == (0, 12)
        assert response.compared_high_digits == 16
        assert str(seed)[:16] == str(expected)[:16]
        assert str(seed)[-9:] == str(expected)[-9:]
        assert response.source_width == len(str(seed))
        assert response.emitted_width == len(str(expected))
        assert response.crop == 4 and response.high_trim == 4
        assert response.remaining_clearance == 39
        assert 0 < response.comparison_work <= 10000
        assert (ledger.entries, ledger.nodes) == before
        response.require_owner(owner, max_work=10000)
        with pytest.raises(ValueError, match="no longer matches"):
            replace(response, emitted_width=response.emitted_width + 1).require_owner(
                owner, max_work=10000
            )
        assert (ledger.entries, ledger.nodes) == before
    with pytest.raises((ValueError, RuntimeError)):
        response.require_owner(owner, max_work=10000)


def test_cone_rejects_altered_halo_and_unfunded_or_uncovered_requests() -> None:
    with FiveReverseTerm(
        _seed(mutated=True), 24, max_steps=24, max_state_bits=2048
    ) as owner:
        owner.read_digit_band(0, 9)
        before = owner.resource_ledger.entries, owner.resource_ledger.nodes
        assert (
            owner.checked_wake_cone_comparison(horizon_pairs=6, max_work=10000) is None
        )
        assert (owner.resource_ledger.entries, owner.resource_ledger.nodes) == before
    with FiveReverseTerm(_seed(), 24, max_steps=24, max_state_bits=2048) as owner:
        owner.read_digit_band(0, 9)
        before = owner.resource_ledger.entries, owner.resource_ledger.nodes
        assert (
            owner.checked_wake_cone_comparison(horizon_pairs=7, max_work=10000) is None
        )
        with patch(
            "number_compiler.sequences.five_reverse.wake_cone_return.padded_h_execute_slp",
            side_effect=AssertionError("unfunded producer was entered"),
        ):
            with pytest.raises(BlockContextBudgetExceeded):
                owner.checked_wake_cone_comparison(horizon_pairs=6, max_work=1)
        with pytest.raises(BlockContextBudgetExceeded):
            owner.checked_wake_cone_comparison(horizon_pairs=6, max_work=4)
        assert (owner.resource_ledger.entries, owner.resource_ledger.nodes) == before


def test_cone_projects_only_complete_pair_widths_from_emitted_source() -> None:
    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )

    seed = _seed()
    emitted = _physical(seed, 12)
    widths = _physical_widths(emitted, 4)
    with FiveReverseTerm(seed, 24, max_steps=24, max_state_bits=2048) as owner:
        owner.read_digit_band(0, 9)
        receipt = owner.checked_wake_cone_comparison(horizon_pairs=6, max_work=10000)
        assert receipt is not None
        before = owner.resource_ledger.entries, owner.resource_ledger.nodes
        for count in (2, 4):
            demand = LucasPhaseDemand(count)
            selected = owner.selected_wake_cone_pair_width(
                receipt, demand, WidthChannel.WIDTH, max_work=10000
            )
            assert selected.residue_mod9 == (widths[count] - widths[0]) % 9
            assert selected.physical_admission_digits == widths[0]
        second_pair = owner.selected_wake_cone_pair_width(
            receipt, LucasPhaseDemand(4, required=2), WidthChannel.WIDTH, max_work=10000
        )
        assert second_pair.residue_mod9 == (widths[4] - widths[2]) % 9
        for demand, channel in (
            (LucasPhaseDemand(4, required=1), WidthChannel.WIDTH),
            (LucasPhaseDemand(4, required=1), WidthChannel.BIRTH),
            (LucasPhaseDemand(14), WidthChannel.WIDTH),
        ):
            assert (
                owner.selected_wake_cone_pair_width(
                    receipt, demand, channel, max_work=10000
                ).residue_mod9
                is None
            )
        with pytest.raises(ValueError, match="no longer matches"):
            owner.selected_wake_cone_pair_width(
                replace(receipt, high_trim=receipt.high_trim + 1),
                LucasPhaseDemand(2),
                WidthChannel.WIDTH,
                max_work=10000,
            )
        with pytest.raises(BlockContextBudgetExceeded):
            owner.selected_wake_cone_pair_width(
                receipt,
                LucasPhaseDemand(2),
                WidthChannel.WIDTH,
                max_work=receipt.comparison_work,
            )
        assert (owner.resource_ledger.entries, owner.resource_ledger.nodes) == before


def test_cone_projects_all_complete_pairs_within_issued_horizon() -> None:
    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )

    seed = _seed()
    current = _physical(seed, 12)
    widths = _physical_widths(current, 36)
    with FiveReverseTerm(seed, 48, max_steps=48, max_state_bits=2048) as owner:
        owner.read_digit_band(0, 9)
        receipt = owner.checked_wake_cone_comparison(horizon_pairs=18, max_work=10000)
        assert receipt is not None
        before = owner.resource_ledger.entries, owner.resource_ledger.nodes
        from number_compiler.resources.metric_keys.five_reverse import (
            FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS,
        )

        for demand in (
            LucasPhaseDemand(36),
            LucasPhaseDemand(36, required=2),
            LucasPhaseDemand(36, forbidden=2),
        ):
            before_joins = owner.resource_ledger.counters.get(
                FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS, 0
            )
            selected = owner.selected_wake_cone_pair_width(
                receipt, demand, WidthChannel.WIDTH, max_work=10000
            )
            assert (
                owner.resource_ledger.counters[FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS]
                - before_joins
                == 40
            )
            expected = sum(
                widths[tick + 1] - widths[tick]
                for tick in range(36)
                if demand.contains(tick)
            )
            assert selected.residue_mod9 == expected % 9
            assert selected.source_port_layers == 12
        for demand in (
            LucasPhaseDemand(38),
            LucasPhaseDemand(35),
            LucasPhaseDemand(36, required=1),
        ):
            assert (
                owner.selected_wake_cone_pair_width(
                    receipt, demand, WidthChannel.WIDTH, max_work=10000
                ).residue_mod9
                is None
            )
        assert (owner.resource_ledger.entries, owner.resource_ledger.nodes) == before


def test_initial_selected_width_uses_one_guarded_cone_and_exact_coordinates() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.resources.metric_keys.arithmetic_automata import (
        REFLECTED_STRIP_WAKE_ADMISSIONS,
    )
    from number_compiler.resources.metric_keys.arithmetic_carry import (
        REFLECTED_H_PRIMITIVE_TRANSITIONS,
    )
    from number_compiler.resources.metric_keys.five_reverse import (
        FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return

    seed = _seed()
    widths = _physical_widths(seed, 36)
    original = padded_h_execute_slp
    with patch.dict(os.environ, {"NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1"}):
        with FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=2048) as owner:
            before = owner.resource_ledger.entries, owner.resource_ledger.nodes
            with patch.object(
                wake_cone_return, "padded_h_execute_slp", wraps=original
            ) as cone:
                selected = owner.selected_pair_width(
                    LucasPhaseDemand(36), WidthChannel.WIDTH
                )
            assert cone.call_count == 1
            assert selected.residue_mod9 == (widths[36] - widths[0]) % 9
            assert selected.physical_admission_digits == widths[0]
            assert selected.source_port_layers == 12
            counters = owner.resource_ledger.counters
            assert counters[REFLECTED_STRIP_WAKE_ADMISSIONS] == 1
            assert 0 < counters[REFLECTED_H_PRIMITIVE_TRANSITIONS] < 10000
            assert counters[FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS] == 40
            assert (
                owner.resource_ledger.entries,
                owner.resource_ledger.nodes,
            ) == before
        from number_compiler.sequences.five_reverse.selected_width import (
            selected_paired_width,
        )

        public = selected_paired_width(
            seed,
            LucasPhaseDemand(36),
            WidthChannel.WIDTH,
            max_steps=48,
            max_state_bits=2048,
        )
        assert public.residue_mod9 == (widths[36] - widths[0]) % 9


def test_initial_selected_width_misses_without_speculative_cone() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )

    seed = _seed()
    demand = LucasPhaseDemand(36)
    for enabled, candidate, limit in (
        ("0", seed, 48),
        ("1", seed + 1, 48),
        ("1", seed, 36),
    ):
        with (
            patch.dict(
                os.environ, {"NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": enabled}
            ),
            patch(
                "number_compiler.sequences.five_reverse.wake_cone_return.padded_h_execute_slp",
                side_effect=AssertionError("unrelated or unfunded cone"),
            ),
            FiveReverseTerm(
                candidate, 0, max_steps=limit, max_state_bits=2048
            ) as owner,
        ):
            assert (
                owner.selected_pair_width(demand, WidthChannel.WIDTH).residue_mod9
                is None
            )


def test_initial_selected_width_cli_uses_original_source_coordinates() -> None:
    import json
    import os
    from contextlib import redirect_stdout
    from io import StringIO

    from number_compiler.api.cli import main
    from number_compiler.sequences.five_reverse import wake_cone_return

    seed = _seed()
    target = _physical(seed, 36)
    output = StringIO()
    with (
        patch.dict(os.environ, {"NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1"}),
        patch.object(
            wake_cone_return,
            "padded_h_execute_slp",
            wraps=padded_h_execute_slp,
        ) as cone,
        redirect_stdout(output),
    ):
        assert (
            main(
                [
                    "5rev10",
                    "--seed",
                    str(seed),
                    "--nth",
                    "36",
                    "--max-steps",
                    "48",
                    "--max-state-bits",
                    "2048",
                    "--info",
                    "arithmetic.hasse",
                    "--hasse-channel",
                    "width",
                    "--no-value",
                    "--format",
                    "json",
                ],
                shared_cache=False,
            )
            == 0
        )
    packet = json.loads(output.getvalue())
    selected = packet["info"]["arithmetic.hasse"]
    assert cone.call_count == 1 and packet["value"] is None
    assert selected["residue_mod9"] == (len(str(target)) - len(str(seed))) % 9
    assert selected["physical_admission_digits"] == len(str(seed))


def test_cone_birth_and_shrink_counts_match_physical_ticks() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse.selected_width import (
        selected_paired_width,
    )

    seed = _seed()
    for source_tick in (0, 12):
        current = _physical(seed, source_tick)
        widths = _physical_widths(current, 36)
        with FiveReverseTerm(seed, 48, max_steps=48, max_state_bits=2048) as owner:
            owner.read_digit_band(0, 9)
            receipt = owner.checked_wake_cone_comparison(
                horizon_pairs=18, max_work=10000
            )
            assert receipt is not None
            for channel in (WidthChannel.BIRTH, WidthChannel.SHRINK):
                for demand in (
                    LucasPhaseDemand(36),
                    LucasPhaseDemand(36, required=2),
                    LucasPhaseDemand(36, forbidden=2),
                ):
                    expected = (
                        sum(
                            channel.select(widths[i + 1] - widths[i])
                            for i in range(36)
                            if demand.contains(i)
                        )
                        % 9
                    )
                    if source_tick == 12:
                        actual = owner.selected_wake_cone_pair_width(
                            receipt, demand, channel, max_work=10000
                        )
                    else:
                        with patch.dict(
                            os.environ,
                            {"NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1"},
                        ):
                            actual = selected_paired_width(
                                seed, demand, channel, max_steps=48, max_state_bits=2048
                            )
                    assert actual.residue_mod9 == expected
                    assert actual.physical_admission_digits == widths[0]
            for channel in (WidthChannel.BIRTH, WidthChannel.SHRINK):
                selected = owner.selected_wake_cone_pair_width(
                    receipt, LucasPhaseDemand(36, required=1), channel, max_work=10000
                )
                assert selected.residue_mod9 is None


def test_cone_birth_shrink_cli_on_initial_source() -> None:
    import json
    import os
    from contextlib import redirect_stdout
    from io import StringIO

    from number_compiler.api.cli import main
    from number_compiler.arithmetic.automata.hasse_phase import WidthChannel

    seed = _seed()
    widths = _physical_widths(seed, 36)
    for channel in (WidthChannel.BIRTH, WidthChannel.SHRINK):
        expected = (
            sum(
                channel.select(b - a)
                for a, b in zip(widths[:-1], widths[1:], strict=True)
            )
            % 9
        )
        output = StringIO()
        with (
            patch.dict(
                os.environ, {"NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1"}
            ),
            redirect_stdout(output),
        ):
            assert (
                main(
                    [
                        "5rev10",
                        "--seed",
                        str(seed),
                        "--nth",
                        "36",
                        "--max-steps",
                        "48",
                        "--max-state-bits",
                        "2048",
                        "--info",
                        "arithmetic.hasse",
                        "--hasse-channel",
                        channel.value,
                        "--no-value",
                        "--format",
                        "json",
                    ],
                    shared_cache=False,
                )
                == 0
            )
        selected = json.loads(output.getvalue())["info"]["arithmetic.hasse"]
        assert selected["residue_mod9"] == expected
        assert selected["physical_admission_digits"] == widths[0]


def test_periodic_high_grammar_reissues_finite_widths_without_h_cone() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return
    from number_compiler.sequences.five_reverse.padded_train import FivePaddedWake
    from number_compiler.sequences.five_reverse.source_adapter import (
        FiveReverseSourceAdapter,
    )
    from number_compiler.sequences.five_reverse.wake_cone_return import (
        FiveWakeConeComparison,
    )

    seed = int("7" + "33516483" * 100 + "1" * 25 + ("512966670" + "3" * 121)[::-1])
    widths = _physical_widths(seed, 96)
    issued: list[FiveWakeConeComparison | None] = []
    original = wake_cone_return.periodic_issued_wake_cone

    def capture(
        adapter: FiveReverseSourceAdapter,
        scratch_owner: int,
        wake: FivePaddedWake,
        horizon_pairs: int,
        max_work: int,
        *,
        on_reserve: Callable[[int], None] | None = None,
    ) -> FiveWakeConeComparison | None:
        result = original(
            adapter, scratch_owner, wake, horizon_pairs, max_work, on_reserve=on_reserve
        )
        issued.append(result)
        return result

    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    with patch.dict(os.environ, env):
        for ticks in (36, 48, 96):
            with FiveReverseTerm(
                seed, 0, max_steps=ticks + 12, max_state_bits=8192
            ) as owner:
                before = owner.resource_ledger.entries, owner.resource_ledger.nodes
                with (
                    patch.object(
                        wake_cone_return,
                        "periodic_issued_wake_cone",
                        side_effect=capture,
                    ),
                    patch.object(
                        wake_cone_return,
                        "padded_h_execute_slp",
                        side_effect=AssertionError("H cone"),
                    ),
                ):
                    for channel in WidthChannel:
                        demand = LucasPhaseDemand(ticks)
                        result = owner.selected_pair_width(demand, channel)
                        expected = (
                            sum(
                                channel.select(widths[i + 1] - widths[i])
                                for i in range(ticks)
                            )
                            % 9
                        )
                        assert result.residue_mod9 == expected
                        assert result.physical_admission_digits == widths[0]
                assert owner.resource_ledger.entries == before[0]
                assert owner.resource_ledger.nodes == before[1]
    assert len(issued) == 9
    assert all(
        item is not None
        and item.source_work_bound > 0
        and item.crop == 4
        and item.high_trim == 4
        and item.emitted_width - item.source_width == 4
        for item in issued
    )


def test_periodic_high_grammar_rejects_mutation_and_preserves_fallback() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return

    head = "7" + "33516483" * 23
    altered = head[:10] + str((int(head[10]) + 1) % 10) + head[11:]
    seed = int(altered + "1" * 25 + ("512966670" + "3" * 51)[::-1])
    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    with (
        patch.dict(os.environ, env),
        FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=2048) as owner,
        patch.object(
            wake_cone_return,
            "padded_h_execute_slp",
            wraps=padded_h_execute_slp,
        ) as cone,
    ):
        result = owner.selected_pair_width(LucasPhaseDemand(36), WidthChannel.WIDTH)
        assert result.residue_mod9 is None
        assert cone.call_count == 1


def test_periodic_hit_and_miss_debit_source_and_grammar_work() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return
    from number_compiler.sequences.five_reverse.source_adapter import (
        FiveReverseSourceAdapter,
    )

    head = "7" + "33516483" * 23
    head = head[:45] + str((int(head[45]) + 1) % 10) + head[46:]
    seed = int(head + "1" * 25 + ("512966670" + "3" * 51)[::-1])
    demand = LucasPhaseDemand(36)
    width = len(str(seed))
    width_bound = (seed.bit_length() * 30103 + 99999) // 100000
    source_work = 5 * width_bound + 384
    grammar_work = 2 * seed.bit_length() + 4 * width + 24 * (2 * 18 + 4 + 12) + 512
    projection_work = (
        2 * seed.bit_length() + 4 * width + 4 * 14 + 1024 + 72 * ((36).bit_length() + 1)
    )
    with FiveReverseTerm(seed, 48, max_steps=48, max_state_bits=2048) as owner:
        owner.read_digit_band(0, 9)
        comparison = owner.checked_wake_cone_comparison(
            horizon_pairs=18, max_work=10000
        )
        assert comparison is not None
        compare_work = comparison.comparison_work
    original = wake_cone_return.selected_initial_wake_cone_width
    cone = padded_h_execute_slp
    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    for candidate, budget, expected_h_calls, accepted in (
        (_seed(), source_work + grammar_work + projection_work - 1, 0, False),
        (_seed(), source_work + grammar_work + projection_work, 0, True),
        (seed, source_work + grammar_work - 1, 0, False),
        (seed, source_work + grammar_work + 3, 0, False),
        (
            seed,
            source_work + grammar_work + compare_work + projection_work - 1,
            1,
            False,
        ),
        (seed, source_work + grammar_work + compare_work + projection_work, 1, True),
    ):

        def limited(
            adapter: FiveReverseSourceAdapter,
            scratch_owner: int,
            requested: LucasPhaseDemand,
            channel: WidthChannel,
            max_work: int,
            *,
            cap: int = budget,
        ) -> object:
            return original(
                adapter, scratch_owner, requested, channel, min(max_work, cap)
            )

        with (
            patch.dict(os.environ, env),
            patch.object(
                wake_cone_return,
                "selected_initial_wake_cone_width",
                side_effect=limited,
            ),
            patch.object(
                wake_cone_return, "padded_h_execute_slp", wraps=cone
            ) as h_calls,
            patch.object(
                wake_cone_return,
                "acquire_wake_high_prefix",
                side_effect=(
                    AssertionError("unfunded grammar source read")
                    if budget < source_work + grammar_work
                    else wake_cone_return.acquire_wake_high_prefix
                ),
            ) as acquisition,
            FiveReverseTerm(candidate, 0, max_steps=48, max_state_bits=2048) as owner,
        ):
            before = owner.resource_ledger.entries, owner.resource_ledger.nodes
            result = owner.selected_pair_width(demand, WidthChannel.WIDTH)
            assert (result.residue_mod9 is not None) is accepted
            assert h_calls.call_count == expected_h_calls
            if budget < source_work + grammar_work:
                assert acquisition.call_count == 0
            else:
                assert acquisition.call_count >= 1
            assert (
                owner.resource_ledger.entries,
                owner.resource_ledger.nodes,
            ) == before


def test_periodic_second_reissue_uses_the_real_next_inlet_and_clearance() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return

    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_WIDTH": "0",
    }
    observed: list[str] = []
    for clearance in (24, 25):
        seed = int(
            "7" + "33516483" * 23 + "1" * 25 + ("512966670" + "3" * clearance)[::-1]
        )
        first = _physical(seed, 12)
        second = _physical(seed, 24)
        assert str(first)[:16] == str(seed)[:16]
        if clearance == 25:
            assert str(second)[:4] == str(first)[:4]
        observed.append(str(second)[::-1][:28])
        with (
            patch.dict(os.environ, env),
            patch.object(
                wake_cone_return,
                "padded_h_execute_slp",
                side_effect=AssertionError("H cone"),
            ),
            FiveReverseTerm(seed, 0, max_steps=24, max_state_bits=2048) as owner,
        ):
            selected = owner.selected_pair_width(
                LucasPhaseDemand(12), WidthChannel.WIDTH
            )
            if clearance == 25:
                assert selected.residue_mod9 == (len(str(first)) - len(str(seed))) % 9
            else:
                assert selected.residue_mod9 is None
    assert observed == [
        "5129666703296667032966670846",
        "5129666703296667032966670384",
    ]


def test_periodic_reissues_compose_through_the_entire_clearance() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return

    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_WIDTH": "0",
    }
    final_inlets: list[str] = []
    for clearance in (108, 109):
        seed = int(
            "7" + "33516483" * 100 + "1" * 25 + ("512966670" + "3" * clearance)[::-1]
        )
        source_width = len(str(seed))
        value = seed
        at_selected_horizon = 0
        for lap in range(1, 10):
            value = _physical(value, 12)
            if lap == 8:
                at_selected_horizon = len(str(value))
            if clearance == 109:
                remaining = clearance - 12 * lap
                low = "512966670" + "32966670" * lap + "3" * remaining
                assert str(value)[::-1].startswith(low)
                assert len(str(value)) == source_width + 4 * lap
                count = 2 * (48 - 6 * (lap - 1)) + 4
                assert str(value)[:count] == str(seed)[:count]
        final_inlets.append(str(value)[::-1][81:85])
        with (
            patch.dict(os.environ, env),
            patch.object(
                wake_cone_return,
                "padded_h_execute_slp",
                side_effect=AssertionError("H cone"),
            ),
            FiveReverseTerm(seed, 0, max_steps=108, max_state_bits=8192) as owner,
        ):
            selected = owner.selected_pair_width(
                LucasPhaseDemand(96), WidthChannel.WIDTH
            )
            if clearance == 109:
                assert selected.residue_mod9 == (at_selected_horizon - source_width) % 9
            else:
                assert selected.residue_mod9 is None
    assert final_inlets == ["8461", "3846"]


def test_periodic_grammar_refuses_forged_shift_before_using_source() -> None:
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
    with (
        patch.dict(os.environ, env),
        patch.object(wake_cone_return, "anchored_prefix_period", return_value=(8, 0)),
        patch.object(
            wake_cone_return,
            "acquire_wake_high_prefix",
            wraps=wake_cone_return.acquire_wake_high_prefix,
        ) as acquire,
        FiveReverseTerm(
            _seed(mutated=True), 0, max_steps=48, max_state_bits=2048
        ) as owner,
    ):
        before = owner.resource_ledger.entries, owner.resource_ledger.nodes
        with pytest.raises(ArithmeticError, match="period disagrees with source"):
            owner.selected_pair_width(LucasPhaseDemand(36), WidthChannel.WIDTH)
        assert acquire.call_count == 1
        assert (owner.resource_ledger.entries, owner.resource_ledger.nodes) == before


def test_compiled_source_ports_reject_changed_phase_and_finite_exhaustion() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return
    from number_compiler.sequences.five_reverse.padded_train import FivePaddedWake
    from number_compiler.sequences.five_reverse.source_adapter import (
        FiveReverseSourceAdapter,
    )
    from number_compiler.sequences.five_reverse.wake_cone_return import (
        FiveWakeConeComparison,
    )

    seed = _seed()
    original = wake_cone_return.periodic_issued_wake_cone

    def altered(
        adapter: FiveReverseSourceAdapter,
        scratch_owner: int,
        wake: FivePaddedWake,
        horizon_pairs: int,
        max_work: int,
        *,
        on_reserve: Callable[[int], None] | None = None,
    ) -> FiveWakeConeComparison | None:
        result = original(
            adapter, scratch_owner, wake, horizon_pairs, max_work, on_reserve=on_reserve
        )
        assert result is not None
        if _part == "width":
            return replace(result, emitted_width=result.emitted_width + 1)
        phases = result.compiled_phases
        assert len(phases) == 6
        index = 5 if _part == "last_trim" else 0
        first = phases[index]
        high = first.high
        if _part == "high":
            changed = replace(
                first, high=((high[0] + 1) % 10, high[1], high[2], high[3])
            )
        elif _part == "low":
            changed = replace(first, low=((first.low[0] + 1) % 10, first.low[1]))
        else:
            changed = replace(first, high_trim=(first.high_trim + 1) % 3)
        return replace(
            result, compiled_phases=(*phases[:index], changed, *phases[index + 1 :])
        )

    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    for _part in ("high", "low", "trim", "last_trim", "width"):
        with (
            patch.dict(os.environ, env),
            FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=2048) as owner,
            patch.object(
                wake_cone_return, "periodic_issued_wake_cone", side_effect=altered
            ),
        ):
            with pytest.raises(ValueError, match="compiled wake|returned width"):
                owner.selected_pair_width(LucasPhaseDemand(36), WidthChannel.WIDTH)

    assert wake_cone_return.periodic_reissues_fit(
        clearance=25, source_slack=0, emitted_slack=0, high_trim=4, horizon_pairs=6
    )
    assert not wake_cone_return.periodic_reissues_fit(
        clearance=24, source_slack=0, emitted_slack=0, high_trim=4, horizon_pairs=6
    )


def test_periodic_schedule_reads_only_funded_high_prefix() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import wake_cone_return

    seed = _seed()
    widths = _physical_widths(seed, 36)
    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    with (
        patch.dict(os.environ, env),
        patch.object(
            wake_cone_return,
            "acquire_wake_high_prefix",
            wraps=wake_cone_return.acquire_wake_high_prefix,
        ) as high,
        patch.object(
            wake_cone_return,
            "digits_lsd",
            side_effect=AssertionError("full source conversion"),
        ),
        FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=2048) as owner,
    ):
        result = owner.selected_pair_width(LucasPhaseDemand(36), WidthChannel.WIDTH)
        assert result.residue_mod9 == (widths[-1] - widths[0]) % 9
        count = 2 * 18 + 16
        assert count < len(str(seed))
        high.assert_called_once_with(seed, len(str(seed)), count)


def test_periodic_width_schedule_repeats_funded_ordered_effect() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.arithmetic.fields.prefix_safety import PrefixSafety

    seed = int("7" + "33516483" * 100 + "1" * 25 + ("512966670" + "3" * 121)[::-1])
    widths = _physical_widths(seed, 96)
    demand = LucasPhaseDemand(96, required=2, forbidden=8)
    observed: list[tuple[PrefixSafety, int]] = []
    original = PrefixSafety.repeat

    def count_effect(effect: PrefixSafety, copies: int) -> PrefixSafety:
        observed.append((effect, copies))
        return original(effect, copies)

    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    with (
        patch.dict(os.environ, env),
        patch.object(PrefixSafety, "repeat", new=count_effect),
        FiveReverseTerm(seed, 0, max_steps=108, max_state_bits=8192) as owner,
    ):
        for channel in WidthChannel:
            selected = owner.selected_pair_width(demand, channel)
            expected = (
                sum(
                    channel.select(widths[i + 1] - widths[i])
                    for i in range(96)
                    if demand.contains(i)
                )
                % 9
            )
            assert selected.residue_mod9 == expected
    period_delta = widths[12] - widths[0]
    assert (
        sum(effect.delta == period_delta and copies == 8 for effect, copies in observed)
        >= 3
    )


def test_source_trim_shared_by_grammar_and_ordered_advance() -> None:
    import os

    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.sequences.five_reverse import (
        padded_edge,
        wake_cone_return,
        wake_reblocking,
    )

    for first in range(10):
        for second in range(10):
            a = 5 * (first % 2)
            b = 5 * (second % 2) + first // 2
            assert padded_edge.five_high_face_trim(first, second) == (
                0 if a else 2 if b == 1 else 1
            )
    seed = _seed()
    widths = _physical_widths(seed, 36)
    env = {
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT": "1",
        "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR": "1",
    }
    with (
        patch.dict(os.environ, env),
        patch.object(
            wake_cone_return,
            "five_high_face_trim",
            wraps=padded_edge.five_high_face_trim,
        ) as grammar_trim,
        patch.object(
            wake_reblocking,
            "five_high_face_trim",
            wraps=padded_edge.five_high_face_trim,
        ) as advance_trim,
        FiveReverseTerm(seed, 0, max_steps=48, max_state_bits=2048) as owner,
    ):
        result = owner.selected_pair_width(LucasPhaseDemand(36), WidthChannel.WIDTH)
        assert result.residue_mod9 == (widths[-1] - widths[0]) % 9
        assert grammar_trim.call_count == 7
        assert advance_trim.call_count == 5
