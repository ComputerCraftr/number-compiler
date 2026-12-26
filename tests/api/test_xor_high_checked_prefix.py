"""High support reuses the fully checked prefix carry without replay."""

import builtins
from fractions import Fraction
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8 import fixed_marker_band, fixed_marker_check
from number_compiler.sequences.xor_rev8.fixed_marker_band import FixedMarkerBand
from tests.support.octal_word_fixture import install_octal_word_spy


@pytest.mark.parametrize(
    ("source", "multiplier", "boundary"),
    (
        (Fraction(8, 7), 2, 373),
        (Fraction(8, 7), 3, 382),
        (RootSeed(2, Fraction(2)), 2, 6879),
        (RootSeed(2, Fraction(2)), 3, 6879),
        (PiOffset(120), 2, 5303),
        (PiOffset(120), 3, 5303),
    ),
)
def test_checked_high_prefix_keeps_budget_and_does_not_repeat_carries(
    source: Fraction | RootSeed | PiOffset, multiplier: int, boundary: int
) -> None:
    def observe(certify_high: bool, work: int) -> tuple[FixedMarkerBand, int, int]:
        producer = checker = 0

        def issue_divmod(left: int, right: int) -> tuple[int, int]:
            nonlocal producer
            producer += 1
            return builtins.divmod(left, right)

        def check_divmod(left: int, right: int) -> tuple[int, int]:
            nonlocal checker
            checker += 1
            return builtins.divmod(left, right)

        with (
            patch.object(fixed_marker_band, "divmod", issue_divmod, create=True),
            patch.object(fixed_marker_check, "divmod", check_divmod, create=True),
        ):
            result = fixed_marker_band.fixed_marker_band(
                source,
                multiplier,
                8,
                4,
                max_state_bits=8192,
                max_work=work,
                max_tail_digits=64,
                certify_high=certify_high,
                allow_native=False,
            )
        return result, producer, checker

    with pytest.raises(BudgetExhausted):
        observe(True, boundary - 1)
    high, issued, checked = observe(True, boundary)
    plain, plain_issued, plain_checked = observe(False, boundary)
    assert high.digits == plain.digits == (0, 0, 0, 0)
    assert high.zero_from_exponent == 8
    assert (issued, checked) == (plain_issued, plain_checked)
    assert issued > 0 and checked > 0


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
def test_checked_high_prefix_keeps_one_native_crossing(
    monkeypatch: pytest.MonkeyPatch,
    source: Fraction | RootSeed | PiOffset,
    multiplier: int,
) -> None:
    expected = fixed_marker_band.fixed_marker_band(
        source,
        multiplier,
        8,
        12,
        max_state_bits=8192,
        max_work=1_000_000,
        max_tail_digits=64,
        certify_high=True,
        allow_native=False,
    )
    calls = install_octal_word_spy(monkeypatch)
    actual = fixed_marker_band.fixed_marker_band(
        source,
        multiplier,
        8,
        12,
        max_state_bits=8192,
        max_work=1_000_000,
        max_tail_digits=64,
        certify_high=True,
    )
    assert actual == expected
    assert len(calls) == 1


def test_high_support_refuses_an_unpublished_checked_carry() -> None:
    with (
        patch.object(
            fixed_marker_band, "check_fixed_marker_witness", return_value=None
        ),
        pytest.raises(ValueError, match="prefix carry was not checked"),
    ):
        fixed_marker_band.fixed_marker_band(
            Fraction(8, 7),
            2,
            8,
            4,
            max_state_bits=8192,
            max_work=1_000_000,
            max_tail_digits=64,
            certify_high=True,
            allow_native=False,
        )


def test_checked_output_projects_all_short_ordered_carry_seams() -> None:
    from itertools import product

    seen: set[str] = set()
    for multiplier in (2, 3):
        for digits in product(range(8), repeat=3):
            for first_inlet in range(multiplier):
                for second_inlet in range(multiplier):
                    first, second = first_inlet, second_inlet
                    pairs: list[tuple[int, int]] = []
                    output: list[int] = []
                    expected: int | None = None
                    for offset, digit in enumerate(digits):
                        if expected is None and first == second:
                            expected = 17 + offset
                        first, left = divmod(multiplier * digit + first, 8)
                        second, right = divmod(multiplier * digit + second, 8)
                        pairs.append((left, digit))
                        output.append(left ^ right)
                    if expected is None and first == second:
                        expected = 20
                    if expected is None:
                        seen.add("no-sync")
                    elif expected == 20:
                        seen.add("last-outlet")
                    elif expected == 17:
                        seen.add("initial")
                    else:
                        seen.add("interior")
                    assert (
                        fixed_marker_band.checked_high_zero_from(
                            17, multiplier, tuple(pairs), tuple(output)
                        )
                        == expected
                    )
    assert seen == {"initial", "interior", "last-outlet", "no-sync"}


@pytest.mark.parametrize(
    ("source", "multiplier", "digit", "zero_from"),
    (
        (Fraction(1, 3), 2, 1, 1),
        (Fraction(1, 4), 3, 6, None),
        (Fraction(1, 2), 3, 1, 1),
    ),
)
def test_high_projection_last_outlet_and_no_sync(
    source: Fraction, multiplier: int, digit: int, zero_from: int | None
) -> None:
    def read(certify: bool) -> tuple[FixedMarkerBand, int]:
        with patch.object(
            fixed_marker_band, "divmod", wraps=builtins.divmod, create=True
        ) as producer:
            value = fixed_marker_band.fixed_marker_band(
                source,
                multiplier,
                0,
                1,
                max_state_bits=8192,
                max_work=1_000_000,
                max_tail_digits=64,
                certify_high=certify,
                allow_native=False,
            )
        return value, producer.call_count

    plain, plain_calls = read(False)
    checked, checked_calls = read(True)
    assert plain.digits == checked.digits == (digit,)
    assert checked.zero_from_exponent == zero_from
    assert checked_calls == plain_calls
