"""The first-hit clock counts ordinary physical Collatz steps."""

import pytest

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
