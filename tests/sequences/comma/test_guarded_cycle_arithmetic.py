"""Independent checks of guarded decimal cycle arithmetic."""

from dataclasses import replace

import pytest

from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety
from number_compiler.sequences.comma.arithmetic import (
    comma_children,
    cycle_transfer,
    decimal_sector,
    safe_complete_cycles,
)
from tests.sequences.comma.support.comma_oracles import (
    literal_children as _literal_children,
)


@pytest.mark.parametrize("leading", range(1, 10))
@pytest.mark.parametrize("digit", range(10))
def test_phase_cycle_is_a_guarded_exact_composition(leading: int, digit: int) -> None:
    source = leading * 100_000 + 100 + digit
    transfer = cycle_transfer(leading, digit)
    safety = PrefixSafety(-transfer.displacement, -transfer.maximum_guard)
    assert safety.repeat(3) == PrefixSafety(
        -3 * transfer.displacement,
        -transfer.maximum_guard - 2 * transfer.displacement,
    )
    assert safe_complete_cycles(source, transfer, 3 * transfer.period) >= 3
    sector = decimal_sector(source)
    assert safety.first_failing_copy(sector.boundary - 1 - source, 3) is None
    value = source
    for _ in range(3 * transfer.period):
        children = _literal_children(value)
        assert len(children) == 1
        value = children[0]
    assert value == source + 3 * transfer.displacement
    assert decimal_sector(value).leading == leading
    assert comma_children(source) == _literal_children(source)


@pytest.mark.parametrize("leading", range(1, 10))
@pytest.mark.parametrize("digit", range(10))
def test_direct_cycle_count_preserves_strict_guard_and_target_clamp(
    leading: int, digit: int
) -> None:
    transfer = cycle_transfer(leading, digit)
    boundary = (leading + 1) * 10_000
    safety = PrefixSafety(-transfer.displacement, -transfer.maximum_guard)
    # H == G, H == G+1 and both sides of later repeated guards are included
    # whenever compatible with the authenticated entering decimal digit.
    guards = [transfer.maximum_guard + i * transfer.displacement for i in range(4)]
    headrooms = {
        h
        for guard in guards
        for h in range(max(1, guard - 10), guard + 11)
        if (-h) % 10 == digit
    }
    for headroom in sorted(headrooms):
        source = boundary - headroom
        for remaining in (
            0,
            transfer.period - 1,
            transfer.period,
            2 * transfer.period,
            4 * transfer.period + 1,
            10**30,
        ):
            target = remaining // transfer.period
            failure = safety.first_failing_copy(headroom - 1, target)
            expected = target if failure is None else failure
            actual = safe_complete_cycles(source, transfer, remaining)
            assert actual == expected
            if actual:
                assert transfer.maximum_guard + (actual - 1) * transfer.displacement < (
                    headroom
                )
            if actual < target:
                assert transfer.maximum_guard + actual * transfer.displacement >= (
                    headroom
                )


@pytest.mark.parametrize("field", ("period", "displacement", "maximum_guard"))
@pytest.mark.parametrize("replacement", (0, 1, -1, False, True))
@pytest.mark.parametrize("remaining", (0, 1000))
def test_cycle_count_rejects_forged_transfer_arithmetic(
    field: str, replacement: int, remaining: int
) -> None:
    forged = replace(cycle_transfer(1, 7), **{field: replacement})
    with pytest.raises(ValueError, match="cycle transfer"):
        safe_complete_cycles(10_007, forged, remaining)


@pytest.mark.parametrize("field", ("leading", "entering_digit"))
def test_cycle_count_rejects_boolean_phase_coordinates(field: str) -> None:
    # True compares equal to one; exact type validation must reject it even
    # when the receiving source's leading digit and phase otherwise agree.
    forged = replace(cycle_transfer(1, 1), **{field: True})
    with pytest.raises(ValueError, match="exact integers"):
        safe_complete_cycles(10_001, forged, 1000)


def test_cycle_count_rejects_foreign_entering_cylinder() -> None:
    with pytest.raises(ValueError, match="another entering cylinder"):
        safe_complete_cycles(10_007, cycle_transfer(2, 7), 1000)
    with pytest.raises(ValueError, match="another entering cylinder"):
        safe_complete_cycles(10_007, cycle_transfer(1, 8), 1000)


def test_cycle_count_does_not_construct_a_generic_safety_observer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("comma cycle counting reopened generic safety observation")

    transfer = cycle_transfer(1, 7)
    monkeypatch.setattr(PrefixSafety, "first_failing_copy", forbidden)
    monkeypatch.setattr(
        "number_compiler.sequences.comma.arithmetic.cycle_transfer", forbidden
    )
    assert safe_complete_cycles(10_007, transfer, 3 * transfer.period) == 3


def test_closed_phase_formula_matches_every_literal_phase_and_guard() -> None:
    for leading in range(1, 10):
        for entering in range(10):
            transfer = cycle_transfer(leading, entering)
            digit = entering
            displacement = maximum_guard = 0
            for _ in range(transfer.period):
                maximum_guard = max(
                    maximum_guard,
                    displacement + 10 * digit + (leading + 1 if leading < 9 else 9),
                )
                displacement += 10 * digit + leading
                digit = (digit + leading) % 10
            assert digit == entering
            assert transfer.displacement == displacement
            assert transfer.maximum_guard == maximum_guard
