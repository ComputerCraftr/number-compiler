"""The first-hit clock counts ordinary physical Collatz steps."""

import pytest

from devtools.verification.oracles.sequence_arithmetic import collatz_literal
from number_compiler.sequences.collatz.carry_boundary import mixed_clock_macros
from number_compiler.sequences.collatz.carry_boundary.boundary_templates import (
    BoundaryActionTemplateMemo,
)
from number_compiler.sequences.collatz.carry_boundary.mixed_clock_macros import (
    MixedClockMacro,
    select_mixed_clock_macro,
)
from number_compiler.sequences.collatz.execution.first_hit import first_collatz_one
from tests.support.oeis import oeis_rows


@pytest.mark.parametrize(("seed", "expected"), oeis_rows("A006577"))
def test_first_hit_matches_independent_rows(seed: int, expected: int) -> None:
    assert first_collatz_one(seed, max_steps=256, max_state_bits=128) == expected
    if expected:
        with pytest.raises(ValueError, match="--max-steps"):
            first_collatz_one(seed, max_steps=expected - 1, max_state_bits=128)


def test_cycle_crossing_and_terminal_preimages() -> None:
    for source, ticks in ((1, 0), (2, 1), (4, 2), (5, 5), (16, 4), (85, 9)):
        assert first_collatz_one(source, max_steps=ticks, max_state_bits=32) == ticks
    exponent = 128
    source = ((1 << exponent) - 1) // 3
    assert (
        first_collatz_one(source, max_steps=exponent + 1, max_state_bits=129)
        == exponent + 1
    )
    with pytest.raises(ValueError, match="--max-state-bits"):
        first_collatz_one(source, max_steps=exponent + 1, max_state_bits=128)


@pytest.mark.parametrize("seed", (0, -1))
def test_nonpositive_seeds_are_rejected(seed: int) -> None:
    with pytest.raises(ValueError):
        first_collatz_one(seed, max_steps=100, max_state_bits=100)


def test_peak_width_is_checked_inside_an_odd_step() -> None:
    with pytest.raises(ValueError, match="--max-state-bits"):
        first_collatz_one(3, max_steps=7, max_state_bits=3)
    assert first_collatz_one(3, max_steps=7, max_state_bits=5) == 7


def test_authenticated_macro_crossing_one_cannot_skip_its_first_hit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields.blank_ledger import BlankLedger
    from number_compiler.sequences.collatz.carry_boundary.dyadic_terminal_cocycle import (
        DyadicTerminalFieldAction,
    )
    from number_compiler.sequences.collatz.execution import first_hit

    odd = DyadicTerminalFieldAction.one_run(1)
    zeros = DyadicTerminalFieldAction.zero_run(3)
    action = odd.then(odd).then(zeros).then(odd)
    assert action.endpoint(3) == 2
    assert action.steps + 3 == 9

    def crossing(source: int, *args: object, **kwargs: object) -> object:
        if source == 3:
            return (None, 3, action, BlankLedger(), (), None)
        return None

    monkeypatch.setattr(first_hit, "admit_next_unified_segment", crossing)
    assert first_collatz_one(3, max_steps=9, max_state_bits=8) == 7


def test_first_hit_reports_performed_work_on_supplied_bounded_ledger() -> None:
    from number_compiler.resources.ledger import ResourceLedger

    ledger = ResourceLedger(10_000, 20_000)
    assert (
        first_collatz_one(27, max_steps=256, max_state_bits=128, ledger=ledger) == 111
    )
    assert ledger.counters["collatz_first_hit_physical_ticks"] == 111
    assert (
        sum(
            ledger.counters.get(key, 0)
            for key in (
                "collatz_first_hit_terminal_actions",
                "collatz_first_hit_halving_actions",
                "collatz_first_hit_segment_actions",
                "collatz_first_hit_odd_actions",
            )
        )
        > 0
    )
    assert ledger.nodes == ledger.entries == 0
    with pytest.raises(ValueError, match="resource limits"):
        first_collatz_one(
            27, max_steps=256, max_state_bits=128, ledger=ResourceLedger()
        )


def test_first_hit_zero_tick_and_refusal_record_only_performed_ticks() -> None:
    from number_compiler.resources.ledger import ResourceLedger

    ledger = ResourceLedger(10_000, 20_000)
    assert first_collatz_one(1, max_steps=0, max_state_bits=1, ledger=ledger) == 0
    assert ledger.counters["collatz_first_hit_physical_ticks"] == 0
    ledger = ResourceLedger(10_000, 20_000)
    with pytest.raises(ValueError, match="--max-steps"):
        first_collatz_one(3, max_steps=1, max_state_bits=8, ledger=ledger)
    assert ledger.counters["collatz_first_hit_physical_ticks"] == 1


@pytest.mark.parametrize("leading_halvings", (0, 53))
def test_mixed_parity_first_hit_uses_guarded_physical_clock(
    leading_halvings: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.collatz.execution import first_hit

    source = (1 << 160) + 48_233_076_155_686_138_603
    seed = source << leading_halvings
    literal = seed
    expected = 0
    while literal != 1:
        literal = 3 * literal + 1 if literal & 1 else literal // 2
        expected += 1

    inspected: list[tuple[int, int]] = []

    def record(
        value: int,
        remaining: int,
        *,
        templates: BoundaryActionTemplateMemo,
        max_preview_bits: int,
        minimum_preview_repeat: int,
    ) -> MixedClockMacro:
        assert value == source
        assert remaining == expected - leading_halvings
        macro = select_mixed_clock_macro(
            value,
            remaining,
            templates=templates,
            max_preview_bits=max_preview_bits,
            minimum_preview_repeat=minimum_preview_repeat,
        )
        assert macro is not None
        assert 0 < macro.odd_symbols < macro.normalized_symbols
        assert macro.physical_ticks == macro.normalized_symbols + macro.odd_symbols
        assert macro.fields.gain == 3**macro.odd_symbols
        inspected.append((macro.physical_ticks, macro.endpoint))
        return macro

    monkeypatch.setattr(mixed_clock_macros, "select_mixed_clock_macro", record)
    ledger = ResourceLedger(10_000, 20_000)
    assert (
        first_hit.first_collatz_one(
            seed, max_steps=expected, max_state_bits=512, ledger=ledger
        )
        == expected
    )
    assert inspected and inspected[0][0] == 108
    first_endpoint = source
    for _ in range(inspected[0][0]):
        first_endpoint = (
            3 * first_endpoint + 1 if first_endpoint & 1 else first_endpoint // 2
        )
    assert inspected[0][1] == first_endpoint
    assert ledger.counters["collatz_first_hit_physical_ticks"] == expected
    assert ledger.counters["collatz_mixed_clock_classifications"] == 32
    assert ledger.nodes == ledger.entries == 0


def test_mixed_parity_first_hit_preserves_short_clock_and_source_guard(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.collatz.execution import first_hit

    source = (1 << 160) + 48_233_076_155_686_138_603
    ledger = ResourceLedger(10_000, 20_000)
    with pytest.raises(ValueError, match="--max-steps"):
        first_hit.first_collatz_one(
            source, max_steps=107, max_state_bits=512, ledger=ledger
        )
    assert ledger.counters["collatz_first_hit_physical_ticks"] == 107
    ledger = ResourceLedger(10_000, 20_000)
    with pytest.raises(ValueError, match="--max-state-bits"):
        first_hit.first_collatz_one(
            source, max_steps=108, max_state_bits=source.bit_length(), ledger=ledger
        )
    assert ledger.counters.get("collatz_first_hit_physical_ticks", 0) == 0

    def mutated(
        value: int,
        remaining: int,
        *,
        templates: BoundaryActionTemplateMemo,
        max_preview_bits: int,
        minimum_preview_repeat: int,
    ) -> MixedClockMacro:
        macro = select_mixed_clock_macro(
            value,
            remaining,
            templates=templates,
            max_preview_bits=max_preview_bits,
            minimum_preview_repeat=minimum_preview_repeat,
        )
        assert macro is not None
        object.__setattr__(macro, "source", macro.source + 2)
        return macro

    monkeypatch.setattr(mixed_clock_macros, "select_mixed_clock_macro", mutated)
    with pytest.raises(ValueError, match="payload changed"):
        first_hit.first_collatz_one(source, max_steps=108, max_state_bits=512)


def test_mixed_parity_candidate_does_not_assume_all_odd_or_mahler_step() -> None:
    source = (1 << 160) + 48_233_076_155_686_138_603
    centered = source
    for _ in range(68):
        centered = (3 * centered + 1) // 2
    assert centered != collatz_literal(source, 108)
    assert first_collatz_one(source, max_steps=1494, max_state_bits=512) == 1494
    changed = source + (1 << 16)
    assert first_collatz_one(changed, max_steps=1021, max_state_bits=512) == 1021


def test_unrepeated_preview_does_not_construct_a_mixed_parent() -> None:
    from number_compiler.resources.ledger import ResourceLedger

    source = (1 << 160) + 48_233_076_155_686_138_603 + (1 << 16)
    ledger = ResourceLedger(10_000, 20_000)
    with pytest.raises(ValueError, match="--max-steps"):
        first_collatz_one(source, max_steps=108, max_state_bits=512, ledger=ledger)
    assert ledger.counters["collatz_mixed_clock_classifications"] == 32
    assert ledger.counters.get("collatz_mixed_clock_cylinder_checks", 0) == 0
    assert ledger.counters.get("collatz_mixed_clock_coefficient_constructions", 0) == 0
