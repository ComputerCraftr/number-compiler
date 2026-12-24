"""Native fixed-marker words remain bound to the checked source witness."""

from fractions import Fraction

import pytest

from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.carry import octal_spatial_action
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed


def _word(
    source: int, reflected: int, width: int, mode: int
) -> tuple[tuple[int, int, int], ...]:
    mask = (1 << (3 * width)) - 1
    rows: list[tuple[int, int, int]] = []
    for inlet in range(mode):
        product = mode * reflected + inlet
        digits = (source ^ product) & mask
        rows.append((digits, product >> (3 * width), (digits.bit_length() + 2) // 3))
    return tuple(rows)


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
    calls: list[tuple[int, ...]] = []

    def kernel(*args: int) -> tuple[tuple[int, int, int], ...]:
        calls.append(args)
        return _word(args[0], args[1], args[2], args[3])

    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    monkeypatch.setattr(octal_spatial_action, "octal_word_kernel", lambda: kernel)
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
        rows = _word(args[0], args[1], args[2], args[3])
        return tuple(
            (digits ^ 1, outlet, ((digits ^ 1).bit_length() + 2) // 3)
            for digits, outlet, _ in rows
        )

    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    monkeypatch.setattr(octal_spatial_action, "octal_word_kernel", lambda: forged)
    with pytest.raises(ValueError, match="output mismatch"):
        NumberCompiler(shared_cache=False).xor_fixed_marker_band(
            Fraction(1, 7), 2, -4, 12
        )


def test_high_support_uses_at_most_one_native_word(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[tuple[int, ...]] = []

    def kernel(*args: int) -> tuple[tuple[int, int, int], ...]:
        calls.append(args)
        return _word(args[0], args[1], args[2], args[3])

    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    monkeypatch.setattr(octal_spatial_action, "octal_word_kernel", lambda: kernel)
    source = Fraction(8**10 + 1, 7)
    NumberCompiler(shared_cache=False).xor_real(source, 2).high_support(
        high_scan=12, fractional_digits=12
    )
    assert len(calls) == 1
