"""Differential checks of the finite coprime carry-border certificate."""

from dataclasses import replace
from fractions import Fraction
from math import gcd
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.carry.constant_run import radix_carry_cell
from number_compiler.arithmetic.carry.coprime_border import (
    CoprimeBorderCertificate,
    CoprimeBorderCFSource,
    coprime_border_certificate,
    issue_coprime_border_orbit,
    verify_coprime_border_orbit,
)
from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.certified_cf_interval import (
    CFReadoutBudget,
    read_guarded_interval,
    read_source_interval,
)


def digits(value: int, radix: int) -> tuple[int, ...]:
    result: list[int] = []
    while value:
        value, digit = divmod(value, radix)
        result.append(digit)
    return tuple(reversed(result)) or (0,)


def step(value: int, radix: int, multiplier: int) -> int:
    reflected = 0
    for digit in reversed(digits(value, radix)):
        reflected = reflected * radix + digit
    return multiplier * reflected


def source_at(radix: int, multiplier: int, tick: int) -> int:
    value = 1
    for _ in range(tick):
        value = step(value, radix, multiplier)
    return value


def test_hex_seed_entry_and_coupled_next_borders() -> None:
    source = source_at(16, 3, 13)
    assert digits(source, 16) == (2, 11, 0, 4, 14, 13, 10, 6, 3)
    issued = coprime_border_certificate(
        source, 16, 3, 13, 2, max_bits=4096, max_work=100000
    )
    assert issued.phase == 1
    exact = coprime_border_certificate(
        source, 16, 3, 13, 2, max_bits=4096, max_work=issued.work_used
    )
    assert exact == issued
    with pytest.raises(BlockContextBudgetExceeded):
        coprime_border_certificate(
            source, 16, 3, 13, 2, max_bits=4096, max_work=issued.work_used - 1
        )
    assert {row.prefix for row in issued.rows} == {(10, 2), (10, 3), (10, 4)}
    assert {row.suffix for row in issued.rows} == {(1, 6)}
    adjacent = coprime_border_certificate(
        source + 16**7, 16, 3, 13, 2, max_bits=4096, max_work=100000
    )
    assert {row.prefix for row in adjacent.rows} == {(10, 2), (10, 3), (10, 4)}
    assert {row.suffix for row in adjacent.rows} == {(4, 6)}
    assert {row.width for row in issued.rows} == {9}
    following = step(source, 16, 3)
    second = coprime_border_certificate(
        following, 16, 3, 14, 2, max_bits=4096, max_work=100000
    )
    assert second.phase == 0
    assert {row.prefix for row in second.rows} == {(1, 2)}
    assert {row.suffix for row in second.rows} == {(13, 14)}
    assert {row.width for row in second.rows} == {10}
    for lead, expected in ((2, 7), (3, 10), (4, 13)):
        for tail in (0x16, 0x46):
            candidate = (0xA0 + lead) * 16**7 + tail
            result = coprime_border_certificate(
                candidate, 16, 3, 14, 2, max_bits=4096, max_work=100000
            )
            assert {row.prefix for row in result.rows} == {(1, 2)}
            assert {row.suffix for row in result.rows} == {(expected, 14)}
    widths = [len(digits(source_at(16, 3, tick), 16)) for tick in range(13, 17)]
    assert tuple(widths[i + 1] - widths[i] for i in range(3)) == (0, 1, 1)


def test_base12_seed_borders_repeat_for_two_observed_cycles() -> None:
    source = source_at(12, 5, 7)
    observed: list[tuple[int, int]] = []
    for tick in range(7, 23):
        actual = digits(source, 12)
        observed.append((actual[0], actual[-1]))
        issued = coprime_border_certificate(
            source, 12, 5, tick, 1, max_bits=4096, max_work=100000
        )
        result = digits(step(source, 12, 5), 12)
        assert any(
            row.prefix == result[:1]
            and row.suffix == result[-1:]
            and row.width == len(result)
            for row in issued.rows
        )
        assert issued.phase == tick % 2
        source = step(source, 12, 5)
    assert observed[:8] == observed[8:]


def test_all_carry_candidates_cover_physical_outputs_and_refuse_caps() -> None:
    checked = 0
    for radix, multiplier in ((5, 2), (12, 5), (16, 3)):
        for source in range(radix**3, radix**3 + 40):
            try:
                issued = coprime_border_certificate(
                    source, radix, multiplier, 0, 1, max_bits=256, max_work=100000
                )
            except ValueError as error:
                assert "normalization" in str(error)
                continue
            result = digits(step(source, radix, multiplier), radix)
            assert any(
                row.prefix == result[:1]
                and row.suffix == result[-1:]
                and row.width == len(result)
                for row in issued.rows
            )
            assert tuple(row.incoming for row in issued.rows) == tuple(
                range(multiplier)
            )
            carry = 0
            for digit in digits(source, radix)[:-1]:
                carry = (multiplier * digit + carry) // radix
            check_physical_row(issued, carry, result)
            checked += 1
    assert checked > 80
    with pytest.raises(ValueError, match="domain"):
        coprime_border_certificate(1234, 10, 5, 0, 1, max_bits=64, max_work=100000)
    with pytest.raises(ValueError, match="normalization"):
        coprime_border_certificate(100, 10, 3, 0, 1, max_bits=64, max_work=100000)
    with pytest.raises(ValueError, match="overlap"):
        coprime_border_certificate(7, 10, 3, 0, 1, max_bits=64, max_work=100000)
    with pytest.raises(BlockContextBudgetExceeded):
        coprime_border_certificate(0x2B04EDA63, 16, 3, 13, 2, max_bits=64, max_work=1)


@pytest.mark.parametrize(
    ("radix", "multiplier", "depth", "entry", "transient", "period", "maximum"),
    [
        (16, 3, 2, 13, 2, 3, 6),
        (8, 3, 4, 13, 21, 6, 32),
        (16, 5, 4, 10, 23, 4, 4),
        (12, 5, 1, 6, 1, 8, 1),
    ],
)
def test_inductive_all_carry_closure_and_indexed_readout(
    radix: int,
    multiplier: int,
    depth: int,
    entry: int,
    transient: int,
    period: int,
    maximum: int,
) -> None:
    limits = dict(max_entry_steps=32, max_states=64, max_phases=64, max_work=10000000)
    issued = issue_coprime_border_orbit(
        1, radix, multiplier, entry, depth, max_bits=8192, **limits
    )
    assert (
        issued.entry_tick,
        issued.cycle_start,
        issued.period,
        max(map(len, issued.phases)),
    ) == (entry, transient, period, maximum)
    assert issued.minimum_gap > 0 and min(issued.width_changes) >= 0
    assert issued.physical_parity(entry + period) == ((entry + period) & 1)
    if period % 2:
        assert issued.physical_parity(entry) != issued.physical_parity(entry + period)
    verify_coprime_border_orbit(issued, **limits)
    exact = issue_coprime_border_orbit(
        1,
        radix,
        multiplier,
        entry,
        depth,
        max_bits=8192,
        **{**limits, "max_work": issued.work_used},
    )
    assert exact == issued and exact.work_used == issued.work_used
    object.__setattr__(exact, "period", exact.period + 1)
    with pytest.raises(ValueError, match="not source-issued"):
        exact.at(entry)
    with pytest.raises(BlockContextBudgetExceeded):
        issue_coprime_border_orbit(
            1,
            radix,
            multiplier,
            entry,
            depth,
            max_bits=8192,
            **{**limits, "max_work": issued.work_used - 1},
        )
    source = source_at(radix, multiplier, entry)
    for tick in range(entry, entry + 90):
        actual = digits(source, radix)
        possible, width = issued.at(tick)
        assert width == len(actual)
        assert (actual[:depth], actual[-depth:]) in possible
        assert width - 2 * depth >= issued.minimum_gap
        source = step(source, radix, multiplier)
    with pytest.raises(BlockContextBudgetExceeded):
        issued.at(100000)
    with pytest.raises(ValueError, match="differs"):
        verify_coprime_border_orbit(replace(issued, period=period + 1), **limits)
    with pytest.raises(ValueError, match="not source-issued"):
        replace(issued, period=period + 1).at(entry)
    with pytest.raises(BlockContextBudgetExceeded, match="query bound"):
        issued.at(1 << 100000)
    phases = list(issued.phases)
    phases[-1] = phases[-1][:-1]
    with pytest.raises(ValueError, match="differs"):
        verify_coprime_border_orbit(replace(issued, phases=tuple(phases)), **limits)
    changed = list(issued.width_changes)
    changed[0] += 1
    with pytest.raises(ValueError, match="differs"):
        verify_coprime_border_orbit(
            replace(issued, width_changes=tuple(changed)), **limits
        )


def test_orbit_entry_normalizes_trailing_zero_and_refuses_weak_guards() -> None:
    limits = dict(max_entry_steps=32, max_states=64, max_phases=64, max_work=10000000)
    seed = int("2b04eda630", 16)
    issued = issue_coprime_border_orbit(seed, 16, 3, 1, 2, max_bits=8192, **limits)
    source = step(seed, 16, 3)
    actual = digits(source, 16)
    possible, width = issued.at(1)
    assert (actual[:2], actual[-2:]) in possible and len(actual) == width
    with pytest.raises(ValueError, match="domain"):
        issue_coprime_border_orbit(
            1, 16, 3, 13, 2, max_bits=8192, **{**limits, "max_entry_steps": 12}
        )
    with pytest.raises(BlockContextBudgetExceeded):
        issue_coprime_border_orbit(
            1, 8, 3, 13, 4, max_bits=8192, **{**limits, "max_states": 2}
        )
    with pytest.raises(BlockContextBudgetExceeded):
        issue_coprime_border_orbit(
            1, 12, 5, 6, 1, max_bits=8192, **{**limits, "max_work": 1}
        )


def test_hostile_source_and_caps_fail_before_source_width(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.carry import coprime_border

    def forbidden(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("unfunded radix width executed")

    monkeypatch.setattr(coprime_border, "radix_width", forbidden)
    with pytest.raises(BlockContextBudgetExceeded):
        coprime_border_certificate(
            1 << 100000, 16, 3, 0, 2, max_bits=64, max_work=100000
        )
    with pytest.raises(BlockContextBudgetExceeded):
        coprime_border_certificate(
            1 << 100000, 16, 3, 0, 2, max_bits=100001, max_work=1
        )
    with pytest.raises(ValueError, match="domain"):
        coprime_border_certificate(1234, 10, 1, 0, 1, max_bits=64, max_work=100000)
    with pytest.raises(ValueError, match="domain"):
        coprime_border_certificate(
            1234, 10**1000, 3, 0, 1, max_bits=64, max_work=100000
        )
    with pytest.raises(ValueError, match="domain"):
        coprime_border_certificate(
            1234, 16, 3, 0, 10**1000, max_bits=64, max_work=100000
        )


@pytest.mark.parametrize(
    "radix,multiplier,depth,entry",
    ((16, 3, 2, 13), (8, 3, 4, 13), (16, 5, 4, 10), (12, 5, 1, 6)),
)
def test_normalized_cf_bracket_contains_physical_source(
    radix: int, multiplier: int, depth: int, entry: int
) -> None:
    limits = dict(max_entry_steps=32, max_states=64, max_phases=64, max_work=10_000_000)
    orbit = issue_coprime_border_orbit(
        1, radix, multiplier, entry, depth, max_bits=8192, **limits
    )
    physical = source_at(radix, multiplier, entry)
    for tick in range(entry, entry + 5):
        _borders, width = orbit.at(tick)
        source = CoprimeBorderCFSource(orbit, tick, width, **limits)
        lower, upper = source.bracket(depth)
        exact = Fraction(physical, radix ** (width - 1))
        assert lower <= exact < upper
        result = read_source_interval(
            source, depth, 9, budget=CFReadoutBudget(depth, 9)
        )
        expected = read_guarded_interval(
            lower, upper, CFReadoutBudget(depth, 9).reserve(depth, 9)
        )
        assert result == expected
        numerator, denominator = exact.numerator, exact.denominator
        for coefficient in result.coefficients:
            digit, remainder = divmod(numerator, denominator)
            assert coefficient == digit and remainder
            numerator, denominator = denominator, remainder
        if depth == 1:
            assert not result.complete and result.coefficients == ()
        physical = step(physical, radix, multiplier)


def normalized_source() -> CoprimeBorderCFSource:
    limits = dict(max_entry_steps=32, max_states=64, max_phases=64, max_work=10_000_000)
    orbit = issue_coprime_border_orbit(1, 16, 3, 13, 2, max_bits=8192, **limits)
    _borders, width = orbit.at(13)
    return CoprimeBorderCFSource(orbit, 13, width, **limits)


def test_normalized_cf_source_refuses_unbound_width_and_unfunded_work() -> None:
    source = normalized_source()
    orbit = source.orbit
    with pytest.raises(ValueError, match="width differs"):
        replace(source, width=source.width + 1).bracket(2)
    with pytest.raises(ValueError, match="not source-issued"):
        replace(source, orbit=replace(orbit, period=orbit.period + 1)).bracket(2)
    with pytest.raises(ValueError, match="not source-issued"):
        replace(source, orbit=replace(orbit, work_used=0)).bracket(2)
    with patch(
        "number_compiler.arithmetic.carry.coprime_border.CoprimeBorderOrbit.at"
    ) as verify:
        with pytest.raises(BlockContextBudgetExceeded, match="work cap"):
            replace(source, max_work=1).bracket(2)
        with pytest.raises(ValueError, match="source digit budget"):
            read_source_interval(source, 2, 1, budget=CFReadoutBudget(1, 1))
        with pytest.raises(ValueError, match="normalized border demand"):
            source.bracket(3)
        verify.assert_not_called()


def test_normalized_cf_reuses_sealed_source_and_replays_work_cap() -> None:
    source = normalized_source()
    orbit = source.orbit
    with patch(
        "number_compiler.arithmetic.carry.coprime_border.issue_coprime_border_orbit"
    ) as issue:
        expected = source.bracket(2)
        assert source.bracket(2) == expected
        issue.assert_not_called()
    low, high = orbit.work_used - 1, source.max_work
    while low + 1 < high:
        middle = (low + high) // 2
        try:
            replace(source, max_work=middle).bracket(2)
        except BlockContextBudgetExceeded:
            low = middle
        else:
            high = middle
    assert replace(source, max_work=high).bracket(2) == expected
    with pytest.raises(BlockContextBudgetExceeded, match="work cap"):
        replace(source, max_work=high - 1).bracket(2)
    with pytest.raises(ValueError, match="normalized border demand"):
        replace(source, max_entry_steps=12).bracket(2)
    with pytest.raises(ValueError, match="verification limits"):
        replace(source, max_states=1).bracket(2)


def check_physical_row(
    issued: CoprimeBorderCertificate, carry: int, result: tuple[int, ...]
) -> None:
    row = issued.rows[carry]
    assert row.incoming == carry
    assert (
        row.prefix == result[: issued.depth] and row.suffix == result[-issued.depth :]
    )
    assert row.width == len(result)


@pytest.mark.parametrize(
    ("radix", "multiplier"),
    [(10, 2), (10, 5), (8, 3), (16, 3), (12, 5), (10, 4)],
)
def test_shared_carry_cells_match_actual_reverse_product(
    radix: int, multiplier: int
) -> None:
    for digit in range(radix):
        for carry in range(multiplier):
            assert radix_carry_cell(radix, multiplier, digit, carry) == divmod(
                multiplier * digit + carry, radix
            )
    for source in (1, radix, radix**3 + 1, radix**4 + radix**2 + 3, radix**5 - 1):
        carry = 0
        output: list[int] = []
        for digit in digits(source, radix):
            carry, emitted = radix_carry_cell(radix, multiplier, digit, carry)
            output.append(emitted)
        if carry:
            output.append(carry)
        result = sum(digit * radix**i for i, digit in enumerate(output))
        assert result == step(source, radix, multiplier)


def test_partial_gcd_carry_is_valid_without_claiming_a_coprime_return() -> None:
    assert gcd(4, 10) == 2
    assert radix_carry_cell(10, 4, 7, 3) == (3, 1)
    with pytest.raises(ValueError, match="domain"):
        coprime_border_certificate(12345, 10, 4, 0, 1, max_bits=128, max_work=100000)
    with pytest.raises(ValueError, match="domain"):
        issue_coprime_border_orbit(
            1,
            10,
            4,
            0,
            1,
            max_bits=128,
            max_entry_steps=1,
            max_states=64,
            max_phases=64,
            max_work=100000,
        )
    with pytest.raises(ValueError, match="divide"):
        OrderedRadixResponse(10, 4)


@pytest.mark.parametrize(("radix", "multiplier"), [(10, 2), (10, 5)])
def test_divisible_window_guard_remains_available(radix: int, multiplier: int) -> None:
    response = OrderedRadixResponse(radix, multiplier)
    assert len(response.open_window(bytes([1, 2, 3, 4, 5]))) == 3


@pytest.mark.parametrize(("radix", "multiplier"), [(8, 3), (16, 3), (12, 5)])
def test_coprime_border_row_uses_the_actual_interior_carry(
    radix: int, multiplier: int
) -> None:
    source = radix**4 + radix**2 + 3
    source_digits = digits(source, radix)
    carry = 0
    for digit in source_digits[:-1]:
        carry, _ = radix_carry_cell(radix, multiplier, digit, carry)
    certificate = coprime_border_certificate(
        source, radix, multiplier, 0, 1, max_bits=128, max_work=100000
    )
    result = digits(step(source, radix, multiplier), radix)
    check_physical_row(certificate, carry, result)
