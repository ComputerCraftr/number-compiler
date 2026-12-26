"""A target guard is reissued only from a checked physical source pair."""

from dataclasses import replace
from unittest.mock import patch

import pytest

from number_compiler import FiveReverseTermQuery, NumberCompiler
from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys.five_reverse import (
    FIVE_REVERSE_PORTABLE_ATTEMPTED_TICKS,
    FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS,
    FIVE_REVERSE_PREFIX_WIDE_GUARD_DIGIT_BOUND,
)
from number_compiler.sequences.five_reverse.ports import (
    FiveBorderPort,
    FiveSourceTransfer,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def test_same_owner_reissues_one_exact_target_guard() -> None:
    with FiveReverseTerm(2580003, 0, max_steps=4, max_state_bits=128) as term:
        receipt = term.admit_prefix_continuation(3)
        assert receipt is not None
        assert receipt.target == 31200255
        assert receipt.initial.initial_nonoverlap_clearance == 3
        assert receipt.target_guard.initial_nonoverlap_clearance == 4
        assert receipt.initial.exact_prefix == 312
        assert receipt.target_guard.exact_prefix == 280
        assert receipt.transfer.steps == 2
        assert tuple(row.physical_tick for row in receipt.transfer.trace) == (0, 1)
        assert receipt.transfer.trace[0].target == receipt.transfer.trace[1].source
        assert isinstance(receipt.transfer.terminal_port, FiveBorderPort)
        assert receipt.transfer.terminal_port.high_digits == (3, 1, 2)
        assert receipt.transfer.terminal_port.low_digits == (5, 5, 2)
        assert not receipt.transfer.physical_repeat_certified
        assert not receipt.transfer.execution_authority
        receipt.validate(term)


def test_continuation_rejects_target_phase_clearance_and_port_mutations() -> None:
    with FiveReverseTerm(2580003, 0, max_steps=4, max_state_bits=128) as term:
        receipt = term.admit_prefix_continuation(3)
        assert receipt is not None
        port = receipt.transfer.terminal_port
        assert isinstance(port, FiveBorderPort)
        mutations = (
            replace(receipt, target=31200010),
            replace(
                receipt,
                target_guard=replace(
                    receipt.target_guard, initial_nonoverlap_clearance=3
                ),
            ),
            replace(
                receipt,
                transfer=replace(
                    receipt.transfer,
                    start_phase=(receipt.transfer.start_phase + 1) % 45,
                ),
            ),
            replace(
                receipt,
                transfer=replace(
                    receipt.transfer, terminal_port=replace(port, low_digits=(0, 1, 0))
                ),
            ),
            replace(
                receipt,
                transfer=replace(
                    receipt.transfer, terminal_port=replace(port, high_digits=(3, 1, 3))
                ),
            ),
        )
        for forged in mutations:
            with pytest.raises(ValueError, match="no longer matches"):
                forged.validate(term)
        with FiveReverseTerm(2580003, 0, max_steps=4, max_state_bits=128) as foreign:
            with pytest.raises(ValueError, match="another owner"):
                receipt.validate(foreign)


def test_selected_width_checks_phase_and_endpoint_before_port_work() -> None:
    with FiveReverseTerm(2580003, 0, max_steps=6, max_state_bits=128) as term:
        receipt = term.admit_prefix_continuation(3)
        assert receipt is not None
        endpoint = receipt.transfer.terminal_port
        assert isinstance(endpoint, FiveBorderPort)
        first, second = receipt.transfer.trace
        assert isinstance(first.target, FiveBorderPort)
        middle = replace(first.target, residue45=(first.target.residue45 + 1) % 45)
        forged = (
            replace(
                receipt,
                transfer=replace(
                    receipt.transfer,
                    start_phase=(receipt.transfer.start_phase + 1) % 45,
                ),
            ),
            replace(
                receipt,
                transfer=replace(
                    receipt.transfer,
                    terminal_port=replace(endpoint, high_digits=(3, 1, 3)),
                ),
            ),
            replace(
                receipt,
                transfer=replace(
                    receipt.transfer,
                    trace=(
                        replace(first, target=middle),
                        replace(second, source=middle),
                    ),
                ),
            ),
        )
        for bad in forged:
            with (
                patch.object(
                    FiveReverseTerm,
                    "prefix_continuation_attempt",
                    return_value=(bad, 2),
                ),
                pytest.raises(ValueError, match="mismatched"),
            ):
                term.selected_pair_width(LucasPhaseDemand(6), WidthChannel.BIRTH)
            assert (
                term.resource_ledger.snapshot().counters.get(
                    FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS, 0
                )
                == 0
            )


def test_continuation_stops_at_first_guard_or_budget_refusal() -> None:
    with FiveReverseTerm(25801, 0, max_steps=4, max_state_bits=128) as term:
        receipt = term.admit_prefix_continuation(3)
        assert receipt is not None and receipt.target == 31225
        assert receipt.target_guard.exact_prefix == 280
        receipt.validate(term)
    with FiveReverseTerm(2580003, 0, max_steps=3, max_state_bits=128) as term:
        with pytest.raises(BlockContextBudgetExceeded, match="remaining step budget"):
            term.admit_prefix_continuation(3)


@pytest.mark.parametrize("digit", range(2, 10))
@pytest.mark.parametrize("zeros", (0, 1))
def test_source_digit_parity_reissues_only_bounded_physical_widths(
    digit: int, zeros: int
) -> None:
    source = (2580003 + 1000 * digit) * 10**zeros
    value = source
    widths = [len(str(value))]
    values = [value]
    for _ in range(9):
        value = 5 * int(str(value)[::-1])
        values.append(value)
        widths.append(len(str(value)))
    with FiveReverseTerm(source, 0, max_steps=9, max_state_bits=128) as term:
        initial = term.admit_source_prefix(3)
        assert initial is not None
        assert initial.exact_prefix(term) == int(str(values[2])[:3])
        receipt = term.admit_prefix_continuation(3)
        assert receipt is not None and receipt.target == values[2]
        assert receipt.target_guard.exact_prefix == int(str(values[4])[:3])
        receipt.validate(term)
        for horizon in range(2, 10):
            for channel in WidthChannel:
                selected = term.selected_pair_width(LucasPhaseDemand(horizon), channel)
                expected = (
                    sum(
                        channel.select(after - before)
                        for before, after in zip(
                            widths[:horizon], widths[1 : horizon + 1], strict=True
                        )
                    )
                    % 9
                )
                if selected.residue_mod9 is not None:
                    assert selected.residue_mod9 == expected
                if horizon == 9:
                    assert selected.residue_mod9 is None


def test_six_widths_use_two_physical_ticks_and_bounded_ordered_ports() -> None:
    from number_compiler.hashlife.interfaces.border_macros import (
        require_exact_temporal_port_join,
    )
    from number_compiler.sequences.five_reverse import prefix_continuation

    with FiveReverseTerm(2580003, 0, max_steps=6, max_state_bits=128) as term:
        with patch.object(
            prefix_continuation,
            "require_exact_temporal_port_join",
            wraps=require_exact_temporal_port_join,
        ) as join:
            selected = term.selected_pair_width(LucasPhaseDemand(6), WidthChannel.BIRTH)
        assert join.call_count == 1
        assert selected.residue_mod9 == 3
        assert selected.physical_admission_steps == 2
        assert selected.physical_post_admission_steps == 0
        counts = term.resource_ledger.snapshot().counters
        assert counts[FIVE_REVERSE_PORTABLE_ATTEMPTED_TICKS] == 2
        assert counts[FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS] == 10
        assert counts[FIVE_REVERSE_PREFIX_WIDE_GUARD_DIGIT_BOUND] == 8


@pytest.mark.parametrize("seed", [2580003, 45506097])
def test_seven_widths_use_the_source_port_with_bounded_work(seed: int) -> None:
    with FiveReverseTerm(seed, 0, max_steps=7, max_state_bits=128) as term:
        selected = term.selected_pair_width(LucasPhaseDemand(7), WidthChannel.BIRTH)
        counts = term.resource_ledger.snapshot().counters
        assert selected.residue_mod9 == 4
        assert selected.physical_admission_steps == 2
        assert selected.physical_post_admission_steps == 0
        assert counts[FIVE_REVERSE_PORTABLE_ATTEMPTED_TICKS] == 2
        assert counts[FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS] == 10
    with FiveReverseTerm(seed, 0, max_steps=6, max_state_bits=128) as term:
        assert (
            term.selected_pair_width(
                LucasPhaseDemand(7), WidthChannel.BIRTH
            ).residue_mod9
            is None
        )
        assert (
            term.resource_ledger.snapshot().counters.get(
                FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS, 0
            )
            == 0
        )


def test_six_widths_check_step_and_bit_limits_before_ordered_work() -> None:
    for steps, bits, admitted in ((5, 128, 0), (6, 35, 2)):
        with FiveReverseTerm(2580003, 0, max_steps=steps, max_state_bits=bits) as term:
            selected = term.selected_pair_width(LucasPhaseDemand(6), WidthChannel.BIRTH)
            assert selected.residue_mod9 is None
            assert selected.physical_admission_steps == admitted
            counts = term.resource_ledger.snapshot().counters
            assert counts.get(FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS, 0) == 0


@pytest.mark.parametrize("seed", [2580003, 45506097])
@pytest.mark.parametrize("channel", list(WidthChannel))
@pytest.mark.parametrize(
    ("horizon", "demand"),
    [
        (6, LucasPhaseDemand(6)),
        (6, LucasPhaseDemand(6, 1)),
        (7, LucasPhaseDemand(7)),
        (7, LucasPhaseDemand(7, 6, 1)),
    ],
)
def test_selected_widths_match_literal_physical_ticks(
    seed: int, channel: WidthChannel, horizon: int, demand: LucasPhaseDemand
) -> None:
    value = seed
    widths: list[int] = []
    for tick in range(horizon):
        following = 5 * int(str(value)[::-1])
        if demand.contains(tick):
            widths.append(channel.select(len(str(following)) - len(str(value))))
        value = following
    with FiveReverseTerm(seed, 0, max_steps=horizon, max_state_bits=128) as term:
        selected = term.selected_pair_width(demand, channel)
    assert selected.residue_mod9 == sum(widths) % 9


def test_six_widths_refuse_failed_wide_guard_and_ambiguous_ports(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.five_reverse import ports

    with FiveReverseTerm(1000101, 0, max_steps=6, max_state_bits=128) as term:
        assert term.admit_prefix_continuation(3) is not None
        result = term.selected_pair_width(LucasPhaseDemand(6), WidthChannel.BIRTH)
        assert result.residue_mod9 is None
        assert (
            term.resource_ledger.snapshot().counters.get(
                FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS, 0
            )
            == 0
        )

    original = ports.advance_guarded_border

    def ambiguous(head: int, tail: int, inlet: int) -> tuple[int, int, int]:
        next_head, next_tail, growth = original(head, tail, inlet)
        return next_head, next_tail + int(inlet == 4), growth

    monkeypatch.setattr(ports, "advance_guarded_border", ambiguous)
    with FiveReverseTerm(2580003, 0, max_steps=6, max_state_bits=128) as term:
        assert (
            term.selected_pair_width(
                LucasPhaseDemand(6), WidthChannel.BIRTH
            ).residue_mod9
            is None
        )


@pytest.mark.parametrize("seed", [2580003, 45506097])
@pytest.mark.parametrize("horizon", [6, 7])
def test_widths_refuse_second_inlet_disagreement(
    monkeypatch: pytest.MonkeyPatch, horizon: int, seed: int
) -> None:
    from number_compiler.sequences.five_reverse import ports

    original = ports.advance_guarded_border
    calls = 0

    def ambiguous_second(head: int, tail: int, inlet: int) -> tuple[int, int, int]:
        nonlocal calls
        calls += 1
        next_head, next_tail, growth = original(head, tail, inlet)
        return next_head, next_tail + int(calls > 5 and inlet == 4), growth

    monkeypatch.setattr(ports, "advance_guarded_border", ambiguous_second)
    with FiveReverseTerm(seed, 0, max_steps=horizon, max_state_bits=128) as term:
        assert (
            term.selected_pair_width(
                LucasPhaseDemand(horizon), WidthChannel.BIRTH
            ).residue_mod9
            is None
        )
        assert (
            term.resource_ledger.snapshot().counters[
                FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS
            ]
            <= 30
        )


def test_intermediate_overflow_refuses_before_the_second_pair() -> None:
    # The fourth value fits in 24 bits, but the third needs 25 bits.
    assert (31002, 100065, 2800005, 25000410, 7000260) == (
        31002,
        5 * int("31002"[::-1]),
        5 * int("100065"[::-1]),
        5 * int("2800005"[::-1]),
        5 * int("25000410"[::-1]),
    )
    with FiveReverseTerm(31002, 0, max_steps=4, max_state_bits=24) as term:
        assert term.admit_prefix_continuation(3) is None
        assert (
            term.resource_ledger.snapshot().counters[
                FIVE_REVERSE_PORTABLE_ATTEMPTED_TICKS
            ]
            == 2
        )


def test_initial_guard_refusal_does_not_open_the_transfer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def fail(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("rejected source opened a physical transfer")

    monkeypatch.setattr(FiveReverseTerm, "source_transfer_with_target", fail)
    with FiveReverseTerm(11000, 0, max_steps=4, max_state_bits=128) as term:
        assert term.admit_prefix_continuation(2) is None


def _refused_continuation(compiler: NumberCompiler) -> SelectedWidth:
    refused = compiler.project_reversal_phase(
        FiveReverseTermQuery(6, seed=25801, max_steps=6, max_state_bits=128),
        LucasPhaseDemand(6),
        "birth",
    )
    assert isinstance(refused, SelectedWidth)
    assert refused.residue_mod9 is None
    return refused


def test_registered_selected_width_uses_the_finite_continuation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original = FiveReverseTerm.source_transfer_with_target
    calls: list[int] = []

    def traced(
        owner: FiveReverseTerm,
    ) -> tuple[FiveSourceTransfer, int]:
        calls.append(owner.seed)
        return original(owner)

    monkeypatch.setattr(FiveReverseTerm, "source_transfer_with_target", traced)
    compiler = NumberCompiler()
    query = FiveReverseTermQuery(4, seed=2580003, max_steps=4, max_state_bits=128)
    selected = compiler.project_reversal_phase(query, LucasPhaseDemand(4), "birth")
    assert isinstance(selected, SelectedWidth)
    assert selected.residue_mod9 == 3
    assert selected.physical_admission_steps == 2
    assert calls == [2580003]
    later = compiler.project_reversal_phase(query, LucasPhaseDemand(4, 2), "birth")
    assert isinstance(later, SelectedWidth)
    assert later.residue_mod9 == 2
    assert later.physical_admission_steps == 2
    refused = _refused_continuation(compiler)
    assert refused.physical_admission_steps == 2
    assert refused.reason == "later selected width needs a closed source seam"
    with FiveReverseTerm(2580003, 0, max_steps=4, max_state_bits=30) as term:
        assert term.admit_prefix_continuation(3) is None
    with FiveReverseTerm(2580003, 1, max_steps=5, max_state_bits=128) as term:
        with pytest.raises(ValueError, match="original source phase"):
            term.admit_prefix_continuation(3)


def test_registered_continuation_consumes_both_typed_clearance_channels(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields.prefix_channels import (
        PrefixChannel,
        PrefixSelection,
        select_prefix_channels,
    )
    from number_compiler.sequences.five_reverse import prefix_admission as admission
    from number_compiler.sequences.five_reverse import prefix_continuation as pc

    original = select_prefix_channels
    original_channel = admission.five_nonoverlap_channel
    observed: list[tuple[tuple[str, int], ...]] = []
    issued: list[tuple[str, int]] = []

    def traced(channels: tuple[PrefixChannel, ...], requested: int) -> PrefixSelection:
        observed.append(tuple((channel.name, channel.balance) for channel in channels))
        return original(channels, requested)

    def channel(name: str, clearance: int) -> PrefixChannel:
        issued.append((name, clearance))
        return original_channel(name, clearance)

    monkeypatch.setattr(admission, "five_nonoverlap_channel", channel)
    monkeypatch.setattr(pc, "select_prefix_channels", traced)
    with FiveReverseTerm(2580003, 0, max_steps=4, max_state_bits=128) as term:
        first = term.admit_source_prefix(3)
        assert first is not None and first.prefix_selection(term, 1).copies == 1
        with pytest.raises(ValueError, match="lacks a source-bound guard"):
            first.prefix_selection(term, 2)
    with pytest.raises(ValueError, match="nonnegative"):
        original_channel("invalid", -1)
    compiler = NumberCompiler()
    result = compiler.project_reversal_phase(
        FiveReverseTermQuery(4, seed=2580003, max_steps=4, max_state_bits=128),
        LucasPhaseDemand(4),
        "birth",
    )
    assert isinstance(result, SelectedWidth)
    assert result.residue_mod9 == 3
    assert observed == [(("initial-nonoverlap", 3), ("target-nonoverlap", 4))]
    assert issued == [
        ("five-prefix-nonoverlap", 3),
        ("initial-nonoverlap", 3),
        ("target-nonoverlap", 4),
    ]
    _refused_continuation(compiler)
    assert len(observed) == 1


@pytest.mark.parametrize("seed", [2580003, 45506097])
@pytest.mark.parametrize("channel", list(WidthChannel))
def test_eighth_width_uses_source_guarded_odd_heads(
    seed: int, channel: WidthChannel
) -> None:
    value = seed
    changes: list[int] = []
    for _ in range(8):
        following = 5 * int(str(value)[::-1])
        changes.append(channel.select(len(str(following)) - len(str(value))))
        value = following
    with FiveReverseTerm(seed, 0, max_steps=8, max_state_bits=128) as term:
        result = term.selected_pair_width(LucasPhaseDemand(8), channel)
        assert result.residue_mod9 == sum(changes) % 9
        assert result.physical_admission_steps == 2
        assert result.physical_post_admission_steps == 0
        assert (
            term.resource_ledger.snapshot().counters[
                FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS
            ]
            == 10
        )
    with FiveReverseTerm(seed, 0, max_steps=7, max_state_bits=128) as term:
        assert (
            term.selected_pair_width(LucasPhaseDemand(8), channel).residue_mod9 is None
        )
        assert (
            term.resource_ledger.snapshot().counters.get(
                FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS, 0
            )
            == 0
        )


def test_eighth_width_rejects_short_and_changed_source() -> None:
    with FiveReverseTerm(25801, 0, max_steps=8, max_state_bits=128) as term:
        assert (
            term.selected_pair_width(
                LucasPhaseDemand(8), WidthChannel.BIRTH
            ).residue_mod9
            is None
        )
        assert (
            term.resource_ledger.snapshot().counters.get(
                FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS, 0
            )
            == 0
        )
    with FiveReverseTerm(2580003, 0, max_steps=8, max_state_bits=128) as term:
        receipt = term.admit_prefix_continuation(3)
        assert receipt is not None
        # The changed interior digit preserves the target's low three digits,
        # decimal width, and residue modulo 45; it is not the issued source.
        forged = replace(receipt, target=receipt.target + 45000)
        assert forged.target % 1000 == receipt.target % 1000
        assert forged.target % 45 == receipt.target % 45
        with patch.object(
            FiveReverseTerm, "prefix_continuation_attempt", return_value=(forged, 2)
        ):
            assert (
                term.selected_pair_width(
                    LucasPhaseDemand(8), WidthChannel.BIRTH
                ).residue_mod9
                is None
            )


def test_zero_strip_same_three_digit_border_needs_exposed_digit() -> None:
    left, right = 2800503360, 2800509360
    assert str(left)[:3] == str(right)[:3] == "280"
    assert left % 1000 == right % 1000 == 360
    assert (left // 1000) % 10 == 3
    assert (right // 1000) % 10 == 9
    assert 5 * int(str(left)[::-1]) == 3165250410
    assert 5 * int(str(right)[::-1]) == 3195250410


def test_registered_eighth_width_uses_the_source_reissue() -> None:
    compiler = NumberCompiler()
    for seed, expected in ((2580003, 5), (45506097, 5), (25801, None)):
        query = FiveReverseTermQuery(8, seed=seed, max_steps=8, max_state_bits=128)
        result = compiler.project_reversal_phase(query, LucasPhaseDemand(8), "birth")
        assert isinstance(result, SelectedWidth)
        assert result.residue_mod9 == expected
        assert result.physical_admission_steps == 2
