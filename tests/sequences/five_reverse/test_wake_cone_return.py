"""Source-issued finite H-cone and ordered seam comparison."""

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
