"""Native fixed-marker words remain bound to the checked source witness."""

import sys
from collections.abc import Callable
from fractions import Fraction
from types import FrameType
from typing import cast

import pytest

from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.carry import octal_spatial_action, octal_word
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from tests.support.octal_word_fixture import install_octal_word_spy, octal_word_oracle
from tests.support.private_attributes import private_test_attribute


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize(
    ("source", "expected_acquisitions"),
    ((Fraction(8, 7), 3), (RootSeed(2, Fraction(2)), 3), (PiOffset(120), 1)),
)
def test_query_reuses_first_product_without_reopening_source(
    monkeypatch: pytest.MonkeyPatch,
    source: Fraction | RootSeed | PiOffset,
    expected_acquisitions: int,
    multiplier: int,
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    monkeypatch.delenv("NUMBER_COMPILER_REV8_WORD_RAM", raising=False)
    expected = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
    native_calls = install_octal_word_spy(monkeypatch)
    acquisitions = checker = 0

    def observe(frame: FrameType, event: str, _arg: object) -> None:
        nonlocal acquisitions, checker
        if event == "call" and frame.f_code.co_name == "first_product_digit":
            acquisitions += 1
        elif event == "call" and frame.f_code.co_name == "check_fixed_marker_witness":
            checker += 1

    previous = sys.getprofile()
    sys.setprofile(observe)
    try:
        actual = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
    finally:
        sys.setprofile(previous)
    assert actual == expected
    assert len(native_calls) == 1
    assert acquisitions == expected_acquisitions
    assert checker == 1


@pytest.mark.parametrize("multiplier", (2, 3))
def test_native_query_decodes_only_its_checked_inlet(
    monkeypatch: pytest.MonkeyPatch, multiplier: int
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    source = Fraction(8, 7)
    monkeypatch.delenv("NUMBER_COMPILER_REV8_WORD_RAM", raising=False)
    expected = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
    calls = install_octal_word_spy(monkeypatch)
    original = cast(
        Callable[[tuple[int, int, int], int], octal_word.OctalWordRow],
        private_test_attribute(octal_word, "_decode_row"),
    )
    decoded: list[int] = []

    def observe(row: tuple[int, int, int], width: int) -> octal_word.OctalWordRow:
        decoded.append(width)
        return original(row, width)

    monkeypatch.setattr(octal_word, "_decode_row", observe)
    assert compiler.xor_fixed_marker_band(source, multiplier, -4, 12) == expected
    assert len(calls) == 1
    assert decoded == [12]


def test_native_query_rejects_bad_unselected_row() -> None:
    calls: list[int] = []

    def corrupt(
        x: int, y: int, width: int, mode: int
    ) -> tuple[tuple[int, int, int], ...]:
        calls.append(1)
        rows = list(octal_word_oracle(x, y, width, mode))
        digits, carry, extent = rows[0]
        rows[0] = (digits, carry, extent + 1)
        return tuple(rows)

    with pytest.raises(RuntimeError, match="invalid native octal action row"):
        octal_word.octal_word_selected_response(corrupt, (1,) * 8, (2,) * 8, 2, 1)
    assert calls == [1]


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize("single", (False, True))
@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
def test_native_query_preserves_first_work_refusal(
    monkeypatch: pytest.MonkeyPatch,
    multiplier: int,
    single: bool,
    source: Fraction | RootSeed | PiOffset,
) -> None:
    compiler = NumberCompiler(shared_cache=False)

    def first_success() -> int:
        low, high = 0, 1_000_000
        while high - low > 1:
            middle = (low + high) // 2
            try:
                compiler.xor_fixed_marker_band(
                    source, multiplier, -4, 12, max_work=middle
                )
            except BudgetExhausted:
                low = middle
            else:
                high = middle
        return high

    monkeypatch.delenv("NUMBER_COMPILER_REV8_WORD_RAM", raising=False)
    boundary = first_success()
    expected = compiler.xor_fixed_marker_band(
        source, multiplier, -4, 12, max_work=boundary
    )
    calls = install_octal_word_spy(monkeypatch)
    if single:

        def selected(
            x: int, y: int, width: int, mode: int, inlet: int
        ) -> tuple[int, int, int]:
            calls.append((x, y, width, mode, inlet))
            return octal_word_oracle(x, y, width, mode)[inlet]

        monkeypatch.setattr(
            octal_spatial_action, "octal_selected_kernel", lambda: selected
        )
    assert first_success() == boundary
    with pytest.raises(BudgetExhausted):
        compiler.xor_fixed_marker_band(
            source, multiplier, -4, 12, max_work=boundary - 1
        )
    calls.clear()
    assert (
        compiler.xor_fixed_marker_band(source, multiplier, -4, 12, max_work=boundary)
        == expected
    )
    assert len(calls) == 1


@pytest.mark.parametrize(
    "source", (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120))
)
@pytest.mark.parametrize("multiplier", (2, 3))
def test_native_word_is_source_checked_and_matches_fallback(
    monkeypatch: pytest.MonkeyPatch,
    source: Fraction | RootSeed | PiOffset,
    multiplier: int,
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    monkeypatch.delenv("NUMBER_COMPILER_REV8_WORD_RAM", raising=False)
    expected = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
    calls = install_octal_word_spy(monkeypatch)
    actual = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
    assert actual == expected
    assert len(calls) == 1
    assert calls[0][2:] == (12, multiplier)
    compiler.xor_fixed_marker_band(source, multiplier, -4, 21)
    assert len(calls) == 1
    with pytest.raises(BudgetExhausted):
        compiler.xor_fixed_marker_band(source, multiplier, -4, 12, max_work=1)
    assert len(calls) == 1


def test_forged_native_output_fails_witness_check(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forged(*args: int) -> tuple[tuple[int, int, int], ...]:
        rows = octal_word_oracle(args[0], args[1], args[2], args[3])
        return tuple(
            (digits ^ 1, outlet, ((digits ^ 1).bit_length() + 2) // 3)
            for digits, outlet, _ in rows
        )

    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    monkeypatch.setattr(octal_spatial_action, "octal_word_kernel", lambda: forged)
    monkeypatch.setattr(octal_spatial_action, "octal_selected_kernel", lambda: None)
    with pytest.raises(ValueError, match="output mismatch"):
        NumberCompiler(shared_cache=False).xor_fixed_marker_band(
            Fraction(1, 7), 2, -4, 12
        )


@pytest.mark.parametrize("multiplier", (2, 3))
def test_single_native_product_uses_source_inlet_and_checker(
    monkeypatch: pytest.MonkeyPatch, multiplier: int
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    source = Fraction(8, 7)
    monkeypatch.delenv("NUMBER_COMPILER_REV8_WORD_RAM", raising=False)
    expected = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
    calls: list[tuple[int, ...]] = []

    def single(
        x: int, y: int, width: int, mode: int, inlet: int
    ) -> tuple[int, int, int]:
        calls.append((x, y, width, mode, inlet))
        return octal_word_oracle(x, y, width, mode)[inlet]

    def forbidden() -> None:
        raise AssertionError("single-inlet query fell back to all inlet products")

    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    monkeypatch.setattr(octal_spatial_action, "octal_selected_kernel", lambda: single)
    monkeypatch.setattr(octal_spatial_action, "octal_word_kernel", forbidden)
    assert compiler.xor_fixed_marker_band(source, multiplier, -4, 12) == expected
    assert len(calls) == 1 and calls[0][2:4] == (12, multiplier)
    assert 0 <= calls[0][4] < multiplier


def test_forged_single_native_output_fails_source_checker(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forged(
        x: int, y: int, width: int, mode: int, inlet: int
    ) -> tuple[int, int, int]:
        digits, carry, _ = octal_word_oracle(x, y, width, mode)[inlet]
        altered = digits ^ 1
        return altered, carry, (altered.bit_length() + 2) // 3

    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    monkeypatch.setattr(octal_spatial_action, "octal_selected_kernel", lambda: forged)
    with pytest.raises(ValueError, match="output mismatch"):
        NumberCompiler(shared_cache=False).xor_fixed_marker_band(
            Fraction(1, 7), 2, -4, 12
        )


def test_high_support_uses_at_most_one_native_word(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls = install_octal_word_spy(monkeypatch)
    source = Fraction(8**10 + 1, 7)
    NumberCompiler(shared_cache=False).xor_real(source, 2).high_support(
        high_scan=12, fractional_digits=12
    )
    assert len(calls) == 1
