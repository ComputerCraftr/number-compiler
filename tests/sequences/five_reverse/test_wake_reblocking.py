"""The returned wake edge is a finite source-bound physical relation."""

from collections.abc import Callable
from dataclasses import replace
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _physical(seed: int, ticks: int) -> int:
    for _ in range(ticks):
        seed = 5 * int(str(seed)[::-1])
    return seed


def test_wake_reblock_binds_actual_width_and_does_not_identify_high_face() -> None:
    source = int("1" * 100 + ("512966670" + "3" * 25)[::-1])
    other_source = source + 9 * 10**50
    targets: list[int] = []
    for seed in (source, other_source):
        expected = _physical(seed, 24)
        targets.append(expected)
        with FiveReverseTerm(seed, 24, max_steps=24, max_state_bits=2048) as owner:
            assert owner.checked_wake_reblocked_tail(max_work=6000) is None
            assert owner.read_digit_band(0, 9) == tuple(map(int, str(seed)[::-1][:9]))
            assert owner.checked_wake_reblocked_tail(max_work=6000) is None
            assert owner.materialize(max_bits=2048) == expected
            attempted = owner.resource_ledger.counters.get(
                "five_reverse_portable_attempted_ticks", 0
            )
            result = owner.checked_wake_reblocked_tail(max_work=6000)
            assert result is not None
            assert (
                owner.resource_ledger.counters.get(
                    "five_reverse_portable_attempted_ticks", 0
                )
                == attempted
            )
            result.require_owner(owner)
            assert (result.initial_width, result.final_width) == (134, 141)
            assert (result.cut, result.offset, result.length) == (132, -7, 9)
            assert (result.frontier, result.remaining_clearance) == ((0, 7), 1)
            assert (
                str(expected)[result.cut :] == str(seed)[result.cut + result.offset :]
            )
        with pytest.raises(ValueError, match="disposed"):
            result.require_owner(owner)
    assert targets[0] != targets[1]
    assert str(targets[0])[77:82] != str(targets[1])[77:82]


def test_wake_reblock_refuses_wrong_phase_and_missing_source_clearance() -> None:
    for clearance, ticks in ((25, 22), (23, 24)):
        seed = int(("512966670" + "3" * clearance + "111")[::-1])
        with FiveReverseTerm(
            seed, ticks, max_steps=ticks, max_state_bits=2048
        ) as owner:
            owner.read_digit_band(0, 9)
            owner.materialize(max_bits=2048)
            assert owner.checked_wake_reblocked_tail(max_work=6000) is None
    seed = int(("512966670" + "3" * 25 + "111")[::-1])
    with FiveReverseTerm(seed, 24, max_steps=24, max_state_bits=2048) as owner:
        with pytest.raises(BlockContextBudgetExceeded):
            owner.checked_wake_reblocked_tail(max_work=0)
        owner.read_digit_band(0, 9)
        owner.materialize(max_bits=2048)
        with pytest.raises(BlockContextBudgetExceeded):
            owner.checked_wake_reblocked_tail(max_work=1)


@pytest.mark.parametrize("clearance,remaining", ((25, 1), (27, 3), (28, 3), (29, 5)))
def test_reissued_clearance_is_consumed_from_the_checked_source(
    clearance: int, remaining: int
) -> None:
    seed = int(("512966670" + "3" * clearance + "111")[::-1])
    expected = _physical(seed, 24)
    with FiveReverseTerm(seed, 24, max_steps=24, max_state_bits=2048) as owner:
        owner.read_digit_band(0, 9)
        assert owner.materialize(max_bits=2048) == expected
        receipt = owner.checked_wake_reblocked_tail(max_work=6000)
        assert receipt is not None
        assert receipt.remaining_clearance == remaining
        assert receipt.terminal_port.decimal_width == len(str(expected))
        result = owner.read_wake_reissued_clearance(
            receipt, count=remaining, max_work=6000
        )
        assert result == (3,) * remaining
        assert tuple(map(int, str(expected)[::-1][25 : 25 + remaining])) == result
        assert (
            owner.read_wake_reissued_clearance(
                receipt, count=remaining + 1, max_work=6000
            )
            is None
        )
        forged = replace(receipt, remaining_clearance=remaining + 2)
        with pytest.raises(ValueError, match="no longer matches"):
            owner.read_wake_reissued_clearance(forged, count=1, max_work=6000)
        forged_high = replace(
            receipt,
            terminal_port=replace(receipt.terminal_port, high_digits=(9, 9, 9)),
        )
        with pytest.raises(ValueError, match="no longer matches"):
            owner.read_wake_reissued_clearance(forged_high, count=1, max_work=6000)


def test_reissued_high_halo_selects_only_the_next_physical_pair() -> None:
    from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety

    suffix = ("512966670" + "3" * 31)[::-1]
    observed: list[tuple[int, int, int]] = []
    effects: list[PrefixSafety] = []
    for prefix in ("1" * 100, "110" + "1" * 97):
        seed = int(prefix + suffix)
        current = _physical(seed, 24)
        middle = _physical(seed, 25)
        final = _physical(seed, 26)
        with FiveReverseTerm(seed, 24, max_steps=30, max_state_bits=2048) as owner:
            owner.read_digit_band(0, 9)
            assert owner.materialize(max_bits=2048) == current
            receipt = owner.checked_wake_reblocked_tail(max_work=10000)
            assert receipt is not None and receipt.remaining_clearance == 7
            guard = owner.selected_wake_reissued_pair_width(
                receipt, horizon_pairs=3, max_work=10000
            )
            assert guard is not None
            assert guard.source_width is not None and guard.first_width is not None
            assert guard.source_width == len(str(current))
            assert guard.first_width == len(str(middle))
            assert guard.second_widths is not None
            assert guard.second_widths == (len(str(final)),) * 5
            assert guard.width_effect == PrefixSafety(2, 0)
            observed.append(
                (guard.source_width, guard.first_width, guard.second_widths[0])
            )
            after_three = _physical(seed, 27)
            after_four = _physical(seed, 28)
            width0 = len(str(current))
            widths = (
                width0,
                len(str(middle)),
                len(str(final)),
                len(str(after_three)),
                len(str(after_four)),
            )
            with (
                patch.object(
                    FiveReverseTerm,
                    "_next",
                    side_effect=AssertionError("scalar replay"),
                ),
                patch.object(
                    FiveReverseTerm,
                    "publish_padded_source",
                    side_effect=AssertionError("source replay"),
                ),
            ):
                composed = owner.selected_wake_reissued_two_pair_effect(
                    receipt, horizon_pairs=3, max_work=10000
                )
            assert composed is not None
            assert composed == PrefixSafety(
                widths[-1] - width0, min(width - width0 for width in widths)
            )
            effects.append(composed)
            assert (
                owner.selected_wake_reissued_pair_width(
                    receipt, horizon_pairs=2, max_work=10000
                )
                is None
            )
            assert (
                owner.selected_wake_reissued_pair_width(
                    receipt, horizon_pairs=4, max_work=10000
                )
                is None
            )
            forged = replace(
                receipt,
                terminal_port=replace(receipt.terminal_port, high_digits=(9, 9, 9)),
            )
            with pytest.raises(ValueError, match="no longer matches"):
                owner.selected_wake_reissued_pair_width(
                    forged, horizon_pairs=3, max_work=10000
                )
            with pytest.raises(ValueError, match="no longer matches"):
                owner.selected_wake_reissued_two_pair_effect(
                    forged, horizon_pairs=3, max_work=10000
                )
            with pytest.raises(BlockContextBudgetExceeded):
                owner.selected_wake_reissued_pair_width(
                    receipt, horizon_pairs=3, max_work=1
                )
            from number_compiler.sequences.five_reverse.padded_train import (
                FivePaddedWake,
            )

            read = FivePaddedWake.read

            def changed_halo(
                wake: FivePaddedWake,
                start: int,
                count: int,
                pairs: int,
                ledger: ResourceLedger,
                scratch_owner: int,
                original: Callable[
                    [FivePaddedWake, int, int, int, ResourceLedger, int],
                    tuple[int, ...] | None,
                ] = read,
            ) -> tuple[int, ...] | None:
                digits = original(wake, start, count, pairs, ledger, scratch_owner)
                if digits is not None and count > 9:
                    return digits[:10] + ((digits[10] + 1) % 10,) + digits[11:]
                return digits

            with (
                patch.object(FivePaddedWake, "read", changed_halo),
                pytest.raises(ValueError, match="actual physical source"),
            ):
                owner.selected_wake_reissued_pair_width(
                    receipt, horizon_pairs=3, max_work=10000
                )
            with (
                patch.object(FivePaddedWake, "read", changed_halo),
                pytest.raises(ValueError, match="actual physical source"),
            ):
                owner.selected_wake_reissued_two_pair_effect(
                    receipt, horizon_pairs=3, max_work=10000
                )
    assert observed == [(147, 148, 149), (148, 149, 150)]
    assert effects == [PrefixSafety(2, 0), PrefixSafety(1, 0)]


def test_high_halo_refuses_physical_budget_and_overlapping_faces() -> None:
    seed = int(("512966670" + "3" * 31 + "111")[::-1])
    with FiveReverseTerm(seed, 24, max_steps=29, max_state_bits=2048) as owner:
        owner.read_digit_band(0, 9)
        owner.materialize(max_bits=2048)
        receipt = owner.checked_wake_reblocked_tail(max_work=6000)
        assert receipt is not None
        assert (
            owner.selected_wake_reissued_pair_width(
                receipt, horizon_pairs=3, max_work=10000
            )
            is None
        )
    seed = int(("512966670" + "3" * 39 + "1")[::-1])
    with FiveReverseTerm(seed, 24, max_steps=38, max_state_bits=2048) as owner:
        owner.read_digit_band(0, 9)
        owner.materialize(max_bits=2048)
        receipt = owner.checked_wake_reblocked_tail(max_work=6000)
        assert receipt is not None and receipt.remaining_clearance == 15
        assert 2 * (3 + 2 * 14) > receipt.final_width
        assert (
            owner.selected_wake_reissued_pair_width(
                receipt, horizon_pairs=7, max_work=10000
            )
            is None
        )


def test_reissued_chronological_events_feed_the_shared_width_selector() -> None:
    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )

    suffix = ("512966670" + "3" * 31)[::-1]
    for prefix in ("1" * 100, "110" + "1" * 97):
        seed = int(prefix + suffix)
        widths = tuple(len(str(_physical(seed, tick))) for tick in range(24, 29))
        changes = tuple(widths[i + 1] - widths[i] for i in range(4))
        with FiveReverseTerm(seed, 24, max_steps=30, max_state_bits=2048) as owner:
            owner.read_digit_band(0, 9)
            owner.materialize(max_bits=2048)
            receipt = owner.checked_wake_reblocked_tail(max_work=10000)
            assert receipt is not None
            with (
                patch.object(
                    FiveReverseTerm,
                    "_next",
                    side_effect=AssertionError("scalar replay"),
                ),
                patch.object(
                    FiveReverseTerm,
                    "publish_padded_source",
                    side_effect=AssertionError("source replay"),
                ),
            ):
                for demand in (
                    LucasPhaseDemand(4),
                    LucasPhaseDemand(4, required=1),
                    LucasPhaseDemand(4, forbidden=1),
                    LucasPhaseDemand(4, forbidden=2),
                    LucasPhaseDemand(4, required=2),
                    LucasPhaseDemand(5, forbidden=4),
                ):
                    for channel in WidthChannel:
                        selected = owner.selected_wake_reissued_width_events(
                            receipt, demand, channel, horizon_pairs=3, max_work=10000
                        )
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
                refused = owner.selected_wake_reissued_width_events(
                    receipt,
                    LucasPhaseDemand(5),
                    WidthChannel.WIDTH,
                    horizon_pairs=3,
                    max_work=10000,
                )
                assert refused.residue_mod9 is None
                assert "coverage" in (refused.reason or "")
    assert receipt is not None
    with FiveReverseTerm(seed, 24, max_steps=30, max_state_bits=2048) as foreign:
        with pytest.raises(ValueError, match="another owner"):
            foreign.selected_wake_reissued_width_events(
                receipt,
                LucasPhaseDemand(4),
                WidthChannel.WIDTH,
                horizon_pairs=3,
                max_work=10000,
            )


@pytest.mark.parametrize("pair", (1, 2))
@pytest.mark.parametrize("damage", ("menu", "border", "middle", "effect"))
def test_initial_wake_rejects_conflicting_guard_widths(pair: int, damage: str) -> None:
    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        WidthChannel,
    )
    from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety
    from number_compiler.sequences.five_reverse import wake_reblocking
    from number_compiler.sequences.five_reverse.prefix_guard import (
        PrefixGuardResult,
        guard_from_source_parts,
    )

    seed = int("310" + "1" * 97 + ("512966670" + "3" * 31)[::-1])
    original = guard_from_source_parts
    calls = 0

    def changed_guard(*args: int) -> PrefixGuardResult | None:
        nonlocal calls
        calls += 1
        guard = original(*args)
        if calls != pair or guard is None:
            return guard
        if damage == "menu":
            assert guard.second_widths is not None
            a, b, c, d, e = guard.second_widths
            return replace(guard, second_widths=(a, b + 1, c, d, e))
        if damage == "border":
            a, b, c, d, e = guard.border_widths
            return replace(guard, border_widths=(a, b + 1, c, d, e))
        if damage == "middle":
            assert guard.source_width is not None and guard.first_width is not None
            assert guard.second_widths is not None
            middle = guard.first_width + 1
            a, b, c, d, e = guard.second_widths
            terminals = (a + 1, b + 1, c + 1, d + 1, e + 1)
            first = middle - guard.source_width
            second = terminals[0] - middle
            effect = PrefixSafety(first, min(0, first)).then(
                PrefixSafety(second, min(0, second))
            )
            return replace(
                guard, first_width=middle, second_widths=terminals, width_effect=effect
            )
        assert guard.width_effect is not None
        delta = guard.width_effect.delta + 1
        return replace(guard, width_effect=PrefixSafety(delta, min(0, delta)))

    with (
        FiveReverseTerm(seed, 0, max_steps=6, max_state_bits=2048) as owner,
        patch.object(wake_reblocking, "guard_from_source_parts", changed_guard),
        pytest.raises(
            ValueError, match="conflicting physical menu|inconsistent physical effect"
        ),
    ):
        owner.selected_pair_width(LucasPhaseDemand(4), WidthChannel.WIDTH)


def test_reissued_three_digit_head_is_not_ordered_halo_return() -> None:
    """The next exposed cell distinguishes equal physical three-digit heads."""
    outcomes: list[tuple[tuple[int, ...], tuple[int, ...], str]] = []
    for head in ("7333", "7335"):
        seed = int(head + "3" * 20 + "1" * 157 + ("512966670" + "3" * 51)[::-1])
        expected = _physical(seed, 24)
        with FiveReverseTerm(seed, 24, max_steps=24, max_state_bits=2048) as owner:
            owner.read_digit_band(0, 9)
            assert owner.materialize(max_bits=2048) == expected
            receipt = owner.checked_wake_reblocked_tail(max_work=10000)
            assert receipt is not None
            assert receipt.remaining_clearance == 27
            assert receipt.final_width - receipt.initial_width == 8
            assert owner.read_wake_reissued_clearance(
                receipt, count=3, max_work=10000
            ) == (3, 3, 3)
            outcomes.append(
                (
                    receipt.initial_port.high_digits,
                    receipt.terminal_port.high_digits,
                    str(expected)[:4],
                )
            )
    assert outcomes == [((7, 3, 3), (7, 3, 3), "7335"), ((7, 3, 3), (7, 0, 0), "7002")]
