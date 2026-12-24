"""Bounded selection, units and family-issued guard controls."""

import pytest

from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety
from number_compiler.arithmetic.fields.prefix_channels import (
    GuardPrecision,
    PrefixChannel,
    PrefixChannelPolicy,
    PrefixMarginUnit,
    select_prefix_channels,
)
from number_compiler.sequences.collatz.carry_boundary.border_harmonic_ring import (
    ZeroTailFreeBorderRing,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def test_all_bounded_failures_agree_with_scalar_observation() -> None:
    for balance in range(9):
        for delta in range(-4, 5):
            effect = PrefixSafety(delta, min(0, delta) - 1)
            for requested in range(9):
                channel = PrefixChannel(
                    "width",
                    PrefixMarginUnit.WIDTH,
                    balance,
                    effect,
                    8,
                    GuardPrecision.EXACT,
                )
                expected = min(requested, 8)
                for index in range(expected):
                    if balance + index * delta + effect.minimum < 0:
                        expected = index
                        break
                assert select_prefix_channels((channel,), requested).copies == expected


def test_multiple_units_and_precision_remain_separate() -> None:
    channels = (
        PrefixChannel(
            "width",
            PrefixMarginUnit.WIDTH,
            4,
            PrefixSafety(-1, -1),
            8,
            GuardPrecision.EXACT,
        ),
        PrefixChannel(
            "digit",
            PrefixMarginUnit.DECIMAL_DIGIT,
            7,
            PrefixSafety(-1, -1),
            3,
            GuardPrecision.CONSERVATIVE,
        ),
        PrefixChannel(
            "bit",
            PrefixMarginUnit.BINARY_BIT,
            8,
            PrefixSafety(-2, -2),
            8,
            GuardPrecision.EXACT,
        ),
        PrefixChannel(
            "valuation",
            PrefixMarginUnit.TWO_ADIC,
            8,
            PrefixSafety(-2, -2),
            8,
            GuardPrecision.EXACT,
        ),
    )
    selected = select_prefix_channels(channels, 8)
    assert selected.copies == 3
    assert selected.channel_limits[1] == ("digit", 3, GuardPrecision.CONSERVATIVE)
    with pytest.raises(ValueError):
        select_prefix_channels((channels[0], channels[0]), 8)
    with pytest.raises(ValueError):
        select_prefix_channels(channels, True)


def test_collatz_issued_capacity_matches_existing_public_selection() -> None:
    for source in range(3, 1000, 10):
        ring = ZeroTailFreeBorderRing.from_source(source)
        for ticks in (0, 1, 4, 16, 100):
            for count in (0, 1, 3, 50):
                selection = ring.prefix_selection(ticks=ticks, returns=count)
                expected = min(ring.return_capacity, ticks // 4, count)
                assert selection.copies == expected
                assert ring.admissible_count(ticks=ticks, returns=count) == expected
                clock = ring.prefix_physical_clock(ticks=ticks, returns=count)
                assert clock.physical_ticks == 4 * expected
                assert clock.physical_ticks <= ticks
                assert selection.channel_limits[0][2] is GuardPrecision.EXACT


def test_five_issued_one_shot_never_authorizes_repetition() -> None:
    with FiveReverseTerm(25801, 0, max_steps=2, max_state_bits=64) as term:
        admission = term.admit_source_prefix(3)
        assert admission is not None
        assert admission.prefix_selection(term, 0).copies == 0
        with pytest.raises(ValueError, match="lacks a source-bound guard"):
            admission.prefix_selection(term, 100)
        selection = admission.prefix_selection(term, 1)
        assert selection.copies == 1
        assert admission.prefix_physical_clock(term, 1).physical_ticks == 2
        assert admission.prefix_physical_clock(term, 0).physical_ticks == 0
        assert selection.channel_limits[0][2] is GuardPrecision.CONSERVATIVE
    with pytest.raises(ValueError):
        admission.prefix_selection(term, 1)


def test_collatz_capacity_against_independent_physical_steps() -> None:
    for source in range(3, 3000, 10):
        ring = ZeroTailFreeBorderRing.from_source(source)
        current = source
        actual = 0
        while True:
            phases: list[int] = []
            target = current
            for _ in range(4):
                phases.append(target % 2)
                target = 3 * target + 1 if target % 2 else target // 2
            if phases != [1, 0, 1, 0] or target % 10 != 3:
                break
            actual += 1
            current = target
            assert actual <= ring.return_capacity
        assert actual == ring.return_capacity


def test_valuation_capacity_does_not_determine_physical_width() -> None:
    short = ZeroTailFreeBorderRing.from_source(23)
    long = ZeroTailFreeBorderRing.from_source(103)
    assert short.return_capacity == long.return_capacity == 1
    assert short.source.bit_length() != long.source.bit_length()
    assert short.prefix_physical_clock(ticks=4, returns=1).physical_ticks == 4
    assert long.prefix_physical_clock(ticks=4, returns=1).physical_ticks == 4


def test_production_bulk_count_uses_typed_selection(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.collatz.carry_boundary.border_return_grammar import (
        select_border_return_macro,
    )

    original = PrefixChannelPolicy.count_certified
    calls: list[int] = []

    def observed(
        policy: PrefixChannelPolicy, certified: int, requested: int, clock: int
    ) -> int:
        count = original(policy, certified, requested, clock)
        calls.append(count)
        return count

    monkeypatch.setattr(PrefixChannelPolicy, "count_certified", observed)
    macro = select_border_return_macro(1023, 16, max_returns=4)
    assert macro is not None
    assert calls == [4]
    literal = 1023
    for _ in range(16):
        literal = 3 * literal + 1 if literal & 1 else literal // 2
    assert macro.endpoint == literal
    assert macro.physical_ticks == 16


def test_conservative_channel_does_not_claim_exact_maximum() -> None:
    conservative = PrefixChannel(
        "conservative-width",
        PrefixMarginUnit.WIDTH,
        1,
        PrefixSafety(-1, -1),
        5,
        GuardPrecision.CONSERVATIVE,
    )
    exact = PrefixChannel(
        "exact-width",
        PrefixMarginUnit.WIDTH,
        1,
        PrefixSafety(),
        5,
        GuardPrecision.EXACT,
    )
    conservative_result = select_prefix_channels((conservative,), 5)
    exact_result = select_prefix_channels((exact,), 5)
    assert conservative_result.copies == 1
    assert conservative_result.channel_limits == (
        ("conservative-width", 1, GuardPrecision.CONSERVATIVE),
    )
    assert exact_result.copies == 5
