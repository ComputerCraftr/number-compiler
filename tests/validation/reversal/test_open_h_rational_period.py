"""Source-issued open period seam stays checked by the rational carry field."""

from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.sequences.double_reverse import open_h_pair, rational


def _local_window(
    row: bytes, radix: int, factor: int, ports: bool
) -> tuple[bytes, bytes]:
    assert not ports
    return bytes(
        (
            factor * ((factor * b) % radix + (factor * a) // radix)
            + factor * ((factor * c) % radix + (factor * b) // radix) // radix
        )
        % radix
        for a, b, c in zip(row, row[1:], row[2:], strict=False)
    ), b""


@pytest.mark.parametrize(
    "radix,multiplier,values",
    [
        (6, 2, (Fraction(3, 5), Fraction(1, 10), Fraction(7, 10))),
        (6, 3, (Fraction(3, 5), Fraction(1, 10), Fraction(7, 10))),
        (10, 2, (Fraction(2, 3), Fraction(1, 6), Fraction(7, 6))),
        (10, 5, (Fraction(2, 3), Fraction(1, 6), Fraction(7, 6))),
        (14, 2, (Fraction(1, 3), Fraction(1, 6), Fraction(7, 6))),
    ],
)
def test_issued_seam_matches_field_without_second_remainder_traversal(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
    multiplier: int,
    values: tuple[Fraction, ...],
) -> None:
    action_calls: list[bytes] = []
    next_calls: list[int] = []
    original = rational._next  # pyright: ignore[reportPrivateUsage]

    def counted(remainder: int, denominator: int, base: int) -> tuple[int, int]:
        next_calls.append(remainder)
        return original(remainder, denominator, base)

    def action(row: bytes, base: int, factor: int, ports: bool) -> tuple[bytes, bytes]:
        action_calls.append(row)
        return _local_window(row, base, factor, ports)

    monkeypatch.setattr(rational, "_next", counted)
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=action),
    )
    for value in values:
        monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
        baseline = rational.radix_repeating_pair(value, radix, multiplier, 4096)
        count = len(next_calls)
        next_calls.clear()
        monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
        result = rational.radix_repeating_pair(value, radix, multiplier, 4096)
        assert result == baseline and len(next_calls) == count
        if (radix, multiplier) != (10, 2):
            assert len(action_calls[-1]) == count + 2
        if (radix, multiplier, value) == (6, 2, Fraction(3, 5)):
            assert action_calls[-1] == bytes((0, 3, 3))
            assert result == Fraction(1, 15)
        next_calls.clear()
    assert len(action_calls) == (0 if (radix, multiplier) == (10, 2) else len(values))


def test_period_native_mismatch_is_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    def bad(
        row: bytes, _radix: int, _multiplier: int, _ports: bool
    ) -> tuple[bytes, bytes]:
        return bytes([5] * (len(row) - 2)), b""

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=bad),
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    with pytest.raises(ValueError, match="checked rational pair"):
        rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 4096)


@pytest.mark.parametrize(
    "family,seed",
    [
        (FamilyId.FIVE_REVERSE, Fraction(1, 6)),
        (FamilyId.TWO_REVERSE_SIX, Fraction(3, 5)),
        (FamilyId.THREE_REVERSE_SIX, Fraction(1, 10)),
        (FamilyId.TWO_REVERSE_FOURTEEN, Fraction(1, 6)),
    ],
)
def test_repeating_rational_real_api_and_cli(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    family: FamilyId,
    seed: Fraction,
) -> None:
    calls: list[bytes] = []

    def action(row: bytes, base: int, factor: int, ports: bool) -> tuple[bytes, bytes]:
        calls.append(row)
        return _local_window(row, base, factor, ports)

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=action),
    )
    compiler = NumberCompiler(shared_cache=False)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    baseline = compiler.nth_rational_reverse(seed, 2, family)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    assert compiler.nth_rational_reverse(seed, 2, family) == baseline
    assert (
        main([family.value, "--seed", str(seed), "--nth", "2"], shared_cache=False) == 0
    )
    assert capsys.readouterr().out.strip() == str(baseline)
    assert len(calls) == 2


def test_decimal_double_reverse_keeps_existing_repeating_owner(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(
        open_h_pair, "reflected_multiply_module", lambda: pytest.fail("wrong owner")
    )
    assert NumberCompiler(shared_cache=False).nth_rational_reverse(
        Fraction(1, 7), 2, FamilyId.DOUBLE_REVERSE
    ) == Fraction(37, 65)


def test_period_missing_native_and_cap_fallback_preserve_field(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    baseline = rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 4096)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(open_h_pair, "reflected_multiply_module", lambda: None)
    assert rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 4096) == baseline
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: pytest.fail("cap must refuse first"),
    )
    with pytest.raises(BudgetExhausted):
        rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 2)


def test_repeating_max_digit_endpoint_declines_to_checked_field() -> None:
    from number_compiler.arithmetic.carry.ordered_radix_response import (
        OrderedRadixResponse,
    )
    from number_compiler.sequences.double_reverse.radix_period_h import (
        checked_open_period_response,
    )

    def action(
        _row: bytes, _radix: int, _multiplier: int, _ports: bool
    ) -> tuple[bytes, bytes]:
        return b"\x05", b""

    assert (
        checked_open_period_response(
            bytearray((0, 5)),
            0,
            1,
            5,
            5,
            Fraction(1),
            OrderedRadixResponse(6, 2),
            action,
            4096,
        )
        is None
    )
