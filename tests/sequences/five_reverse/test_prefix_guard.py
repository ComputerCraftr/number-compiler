"""The conditional prefix is source-bound and never asserts a permanent orbit."""

from collections import deque

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.five_reverse.prefix_guard import (
    prefix_transition,
    source_prefix_after_two,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _literal(seed: int) -> int:
    first = 5 * int(str(seed)[::-1])
    return 5 * int(str(first)[::-1])


def test_physical_width_and_nonoverlap_at_zero_strip_boundary() -> None:
    assert (5 * int("10500"[::-1]), _literal(10500)) == (2505, 25260)
    result = source_prefix_after_two(10500, 2, max_state_bits=64)
    assert result is not None
    assert result.initial_nonoverlap_clearance == 0
    assert result.first_width == 4
    assert result.second_widths == (5, 5, 5, 5, 5)
    assert result.exact_prefix == 25
    assert (5 * int("11000"[::-1]), _literal(11000)) == (55, 275)
    assert source_prefix_after_two(11000, 2, max_state_bits=64) is None


@pytest.mark.parametrize("source", (2589003, 25890030))
def test_decimal_digit_nine_issues_its_actual_parity_face(source: int) -> None:
    first = 5 * int(str(source)[::-1])
    assert first == 15049260
    assert _literal(source) == 31470255
    result = source_prefix_after_two(source, 3, max_state_bits=128)
    assert result is not None
    assert result.first_border == first % 10000 == 9260
    assert result.exact_prefix == 314


def test_bounded_literal_source_menus() -> None:
    for seed in range(100, 5000, 7):
        for width in (2, 3):
            observed = source_prefix_after_two(seed, width, max_state_bits=64)
            if observed is not None:
                first = 5 * int(str(seed)[::-1])
                actual = _literal(seed)
                assert observed.first_width == len(str(first))
                assert observed.initial_nonoverlap_clearance == (
                    len(str(seed).rstrip("0")) - width - 1
                )
                assert observed.second_widths is not None
                assert len(str(actual)) in observed.second_widths
                if observed.width_effect is not None:
                    assert observed.width_effect.delta == len(str(actual)) - len(
                        str(seed)
                    )
                    assert observed.width_effect.minimum == min(
                        0,
                        len(str(first)) - len(str(seed)),
                        len(str(actual)) - len(str(seed)),
                    )
                assert len(str(actual)) >= width
                prefix = int(str(actual)[:width])
                assert prefix in observed.per_carry
                if observed.exact_prefix is not None:
                    assert observed.exact_prefix == prefix


def test_258_conditional_menu_has_bipartite_phase_closure() -> None:
    phase = {258: 1}
    pending = deque([258])
    while pending:
        prefix = pending.popleft()
        for inlet in (0, 1):
            transition = prefix_transition(prefix, 3, inlet)
            assert transition is not None
            for child in transition.per_carry:
                if child in phase:
                    assert phase[child] != phase[prefix]
                else:
                    phase[child] = 1 - phase[prefix]
                    pending.append(child)
    assert len(phase) == 170
    assert sum(value == 1 for value in phase.values()) == 42
    assert sum(value == 0 for value in phase.values()) == 128
    assert {value // 100 for value, p in phase.items() if p == 1} == {2, 4}
    # A leading even source digit makes the next five-reversal end in zero.
    for prefix, p in phase.items():
        if p == 1:
            assert (5 * (prefix // 100)) % 10 == 0


def test_observer_is_source_bound_and_ledgered() -> None:
    with FiveReverseTerm(25801, 0, max_steps=2, max_state_bits=64) as term:
        before = dict(term.resource_ledger.counters)
        result = term.source_prefix_after_two(3)
        assert result is not None
        assert result.exact_prefix == int(str(_literal(25801))[:3])
        assert term.resource_ledger.counters == before
    with FiveReverseTerm(25801, 0, max_steps=1, max_state_bits=64) as term:
        with pytest.raises(BlockContextBudgetExceeded):
            term.source_prefix_after_two(3)


def test_invalid_or_narrow_source_refuses() -> None:
    assert source_prefix_after_two(25801, 3, max_state_bits=15) is None
    assert source_prefix_after_two(2589003, 3, max_state_bits=24) is None
    with pytest.raises(ValueError):
        source_prefix_after_two(25801, True, max_state_bits=64)
    with pytest.raises(ValueError):
        source_prefix_after_two(-1, 3, max_state_bits=64)


def test_decimal_trailing_width_is_not_binary_valuation() -> None:
    value = 111200
    result = source_prefix_after_two(value, 2, max_state_bits=64)
    assert result is not None
    assert result.initial_nonoverlap_clearance == 6 - 2 - 3
    assert (value & -value).bit_length() - 1 != 2


@pytest.mark.parametrize("bad_inlet", (-1, 2, True))
def test_invalid_prefix_inlet_refuses(bad_inlet: int) -> None:
    assert prefix_transition(258, 3, bad_inlet) is None


def test_retired_prefix_source_refuses() -> None:
    with FiveReverseTerm(25801, 0, max_steps=2, max_state_bits=64) as term:
        assert term.source_prefix_after_two(3) is not None
    with pytest.raises(ValueError, match="disposed"):
        term.source_prefix_after_two(3)
