"""Physical-order controls for selected five-reversal width actions."""

import json
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from random import Random
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    WidthChannel,
)
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.sequences.five_reverse.selected_width import (
    selected_paired_width,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _literal(seed: int, ticks: int) -> tuple[int, ...]:
    widths: list[int] = []
    for _ in range(ticks):
        successor = 5 * int(str(seed)[::-1])
        widths.append(len(str(successor)) - len(str(seed)))
        seed = successor
    return tuple(widths)


def test_selected_pair_matches_independent_physical_evolution() -> None:
    rng = Random(6402)
    examples = [0, 1, 2, 5, 10, 20, 101, 120, 1000, 196]
    examples.extend(
        rng.randrange(1, 10**40) * 10 ** rng.randrange(4) for _ in range(500)
    )
    for seed in examples:
        physical = _literal(seed, 2)
        for demand in (
            LucasPhaseDemand(1),
            LucasPhaseDemand(2),
            LucasPhaseDemand(2, 1),
            LucasPhaseDemand(2, 0, 1),
        ):
            for channel in WidthChannel:
                expected = (
                    sum(
                        channel.select(physical[i])
                        for i in range(2)
                        if demand.contains(i)
                    )
                    % 9
                )
                actual = selected_paired_width(
                    seed, demand, channel, max_steps=2, max_state_bits=512
                )
                assert actual.residue_mod9 == expected
                assert actual.physical_post_admission_steps == 0


def test_huge_horizon_with_only_first_pair_selected_avoids_rows() -> None:
    horizon = 10**100
    forbidden = (1 << horizon.bit_length()) - 2
    demand = LucasPhaseDemand(horizon, forbidden=forbidden)
    with (
        patch.object(
            FiveReverseTerm, "_next", side_effect=AssertionError("physical row")
        ),
        patch.object(
            FiveReverseTerm, "_endpoint_value", side_effect=AssertionError("endpoint")
        ),
    ):
        result = selected_paired_width(
            1000, demand, WidthChannel.WIDTH, max_steps=2, max_state_bits=4096
        )
    assert result.residue_mod9 == 7
    assert result.physical_admission_steps == 0
    assert result.physical_post_admission_steps == 0
    assert result.physical_admission_digits == 4


def test_later_selection_and_insufficient_budgets_refuse() -> None:
    demand = LucasPhaseDemand(3)
    result = selected_paired_width(
        1, demand, WidthChannel.WIDTH, max_steps=10, max_state_bits=4096
    )
    assert result.residue_mod9 is None
    assert result.reason == "later selected width needs a closed source seam"
    for steps, bits in ((0, 4096), (2, 1)):
        result = selected_paired_width(
            196,
            LucasPhaseDemand(2),
            WidthChannel.BIRTH,
            max_steps=steps,
            max_state_bits=bits,
        )
        assert result.residue_mod9 is None
    oversized = selected_paired_width(
        10**4300,
        LucasPhaseDemand(1),
        WidthChannel.WIDTH,
        max_steps=1,
        max_state_bits=15000,
    )
    assert oversized.residue_mod9 is None
    assert oversized.reason == "source exceeds the bounded decimal aperture"


def test_same_padded_edges_do_not_identify_future_width_action() -> None:
    left, right = 347001495410, 347058935410
    assert len(str(left)) == len(str(right))
    assert str(left)[:4] == str(right)[:4] == "3470"
    assert str(left)[-4:] == str(right)[-4:] == "5410"
    a, b = _literal(left, 7), _literal(right, 7)
    assert a[:6] == b[:6]
    assert (a[6], b[6]) == (0, 1)
    selector = LucasPhaseDemand(7, 6, 1)
    assert selector.contains(6)
    assert (
        selected_paired_width(
            left, selector, WidthChannel.BIRTH, max_steps=7, max_state_bits=4096
        ).residue_mod9
        is None
    )
    assert (
        selected_paired_width(
            right, selector, WidthChannel.BIRTH, max_steps=7, max_state_bits=4096
        ).residue_mod9
        is None
    )


def test_admission_rechecks_owner_binding() -> None:
    with FiveReverseTerm(196, 0) as owner:
        owner.seed = 169
        with pytest.raises(ValueError, match="source/action binding"):
            owner.selected_pair_width(LucasPhaseDemand(1), WidthChannel.WIDTH)


def _seed(prefix: str, clearance: int = 31) -> int:
    return int(prefix + ("512966670" + "3" * clearance)[::-1])


def test_initial_wake_feeds_ordered_width_birth_and_shrink_without_replay() -> None:
    for prefix in ("100" + "1" * 97, "310" + "1" * 97):
        seed = _seed(prefix)
        changes = _literal(seed, 4)
        with FiveReverseTerm(seed, 0, max_steps=6, max_state_bits=2048) as owner:
            with (
                patch.object(
                    FiveReverseTerm,
                    "_next",
                    side_effect=AssertionError("scalar replay"),
                ),
                patch.object(
                    FiveReverseTerm,
                    "publish_padded_source",
                    side_effect=AssertionError("publisher replay"),
                ),
                patch.object(
                    FiveReverseTerm,
                    "source_transfer_with_target",
                    side_effect=AssertionError("old continuation"),
                ),
            ):
                for demand in (
                    LucasPhaseDemand(4),
                    LucasPhaseDemand(4, required=1),
                    LucasPhaseDemand(4, forbidden=1),
                    LucasPhaseDemand(5, forbidden=4),
                ):
                    for channel in WidthChannel:
                        before = owner.resource_ledger.counters.get(
                            "five_reverse_prefix_port_compositions", 0
                        )
                        selected = owner.selected_pair_width(demand, channel)
                        assert (
                            selected.residue_mod9
                            == sum(
                                channel.select(change)
                                for tick, change in enumerate(changes)
                                if demand.contains(tick)
                            )
                            % 9
                        )
                        assert selected.physical_admission_steps == 0
                        assert selected.source_port_layers == 4
                        assert (
                            owner.resource_ledger.counters[
                                "five_reverse_prefix_port_compositions"
                            ]
                            - before
                            == 4
                        )
    assert _literal(_seed("100" + "1" * 97), 4) == (1, 1, 0, 0)
    assert _literal(_seed("310" + "1" * 97), 4) == (1, 1, 0, -1)


def test_initial_wake_declines_insufficient_clearance_and_keeps_fallback() -> None:
    from number_compiler.sequences.five_reverse.wake_reblocking import (
        selected_initial_wake_width_events,
    )
    from tests.support.private_attributes import private_test_attribute

    for seed, steps in (
        (_seed("1" * 100, 6), 6),
        (_seed("1" * 100), 5),
        (_seed("1", 7), 6),
    ):
        with FiveReverseTerm(seed, 0, max_steps=steps, max_state_bits=2048) as owner:
            issuer = cast(ArenaToken, private_test_attribute(owner, "_issuer"))
            assert (
                selected_initial_wake_width_events(
                    owner, issuer, LucasPhaseDemand(4), WidthChannel.WIDTH
                )
                is None
            )
            result = owner.selected_pair_width(LucasPhaseDemand(4), WidthChannel.WIDTH)
            assert result.source_port_layers is None
            if result.residue_mod9 is not None:
                assert result.residue_mod9 == sum(_literal(seed, 4)) % 9

    seed = _seed("310" + "1" * 97)
    with FiveReverseTerm(
        seed, 0, max_steps=6, max_state_bits=2048, max_context_nodes=4000
    ) as owner:
        result = owner.selected_pair_width(LucasPhaseDemand(4), WidthChannel.SHRINK)
        assert result.residue_mod9 == 1
        assert result.physical_admission_steps == 2
        assert result.source_port_layers is None


def test_public_hasse_no_value_consumes_initial_wake_events() -> None:
    seed = _seed("310" + "1" * 97)
    stdout, stderr = StringIO(), StringIO()
    with (
        redirect_stdout(stdout),
        redirect_stderr(stderr),
        patch.object(
            FiveReverseTerm, "_next", side_effect=AssertionError("scalar replay")
        ),
        patch.object(
            FiveReverseTerm,
            "publish_padded_source",
            side_effect=AssertionError("publisher replay"),
        ),
        patch.object(
            FiveReverseTerm,
            "source_transfer_with_target",
            side_effect=AssertionError("old continuation"),
        ),
    ):
        status = main(
            [
                "5rev10",
                "--seed",
                str(seed),
                "--nth",
                "4",
                "--max-steps",
                "6",
                "--info",
                "arithmetic.hasse",
                "--hasse-channel",
                "shrink",
                "--no-value",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
    assert status == 0 and not stderr.getvalue()
    packet = json.loads(stdout.getvalue())
    info = packet["info"]["arithmetic.hasse"]
    assert packet["value"] is None
    assert info["residue_mod9"] == 1
    assert info["physical_admission_steps"] == 0
    assert info["source_port_layers"] == 4
