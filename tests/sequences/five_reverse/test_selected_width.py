"""Physical-order controls for selected five-reversal width actions."""

from random import Random
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    WidthChannel,
)
from number_compiler.sequences.five_reverse.selected_width import (
    _selected_pair,
    selected_paired_width,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _literal(seed: int, ticks: int) -> tuple[int, ...]:
    widths = []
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
            _selected_pair(owner, LucasPhaseDemand(1), WidthChannel.WIDTH)
