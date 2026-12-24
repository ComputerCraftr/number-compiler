"""The fixed-period route is bounded and preserves the incumbent fallback."""

from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import open_period_fixed, rational


def _evaluate(seed: Fraction, radix: int, multiplier: int, bits: int = 128) -> Fraction:
    return rational.evaluate_radix_rational(
        seed,
        16,
        radix,
        multiplier,
        max_steps=16,
        max_bits=bits,
        integer_owner=lambda *_: pytest.fail("unexpected finite marker"),
    )


def test_fixed_source_route_uses_one_native_entry(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    entries: list[tuple[int, int, int, int]] = []

    def kernel(
        num: int, den: int, base: int, factor: int
    ) -> tuple[bool, int, int, int, int]:
        entries.append((num, den, base, factor))
        return True, 2, 0, 0, 0

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", "1")
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_fixed_point=kernel),
    )
    monkeypatch.setattr(
        rational,
        "radix_repeating_pair",
        lambda *_: pytest.fail("chronological fallback"),
    )
    assert _evaluate(Fraction(2, 3), 14, 2) == Fraction(2, 3)
    assert entries == [(2, 3, 14, 2)]


def test_bad_fixed_descriptor_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_fixed_point=lambda *_: (True, 13, 0, 0, 0)),
    )
    with pytest.raises(ValueError, match="native response"):
        open_period_fixed.admitted_fixed_period(Fraction(2, 3), 14, 2)


def test_low_cap_refuses_before_fixed_issuer(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", "1")
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: pytest.fail("issuer must not run"),
    )
    with pytest.raises(BudgetExhausted, match="radix period"):
        _evaluate(Fraction(2, 3), 14, 2, 7)


@pytest.mark.parametrize(
    "radix,multiplier,value",
    [(6, 2, Fraction(4, 31)), (6, 3, Fraction(12, 31)), (14, 2, Fraction(2, 3))],
)
def test_real_native_fixed_words_match_exact_owner(
    radix: int, multiplier: int, value: Fraction
) -> None:
    module = open_period_fixed.reflected_multiply_module()
    kernel = getattr(module, "open_period_fixed_point", None)
    if not callable(kernel):
        pytest.skip("native fixed-period issuer is not installed")
    result = kernel(value.numerator, value.denominator, radix, multiplier)
    assert result[0] is True and 1 <= result[1] <= 12 and result[2:] == (0, 0, 0)
    assert rational.radix_repeating_pair(value, radix, multiplier, 128) == value
    assert kernel(value.numerator + 1, value.denominator, radix, multiplier)[0] is False


def test_declined_issuer_uses_exact_fallback(monkeypatch: pytest.MonkeyPatch) -> None:
    seed = Fraction(2, 3)
    expected = _evaluate(seed, 14, 2)
    calls: list[int] = []

    def decline(*_args: int) -> tuple[bool, int, int, int, int]:
        calls.append(1)
        return False, 1, 0, 0, 0

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", "1")
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_fixed_point=decline),
    )
    assert _evaluate(seed, 14, 2) == expected
    assert calls == [1]


def test_step_budget_refuses_before_issuer(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", "1")
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: pytest.fail("issuer must not run"),
    )
    with pytest.raises(BudgetExhausted, match="max-steps"):
        rational.evaluate_radix_rational(
            Fraction(2, 3),
            16,
            14,
            2,
            max_steps=15,
            max_bits=128,
            integer_owner=lambda *_: pytest.fail("unexpected finite marker"),
        )


def test_preperiod_source_never_opens_fixed_issuer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", "1")
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: pytest.fail("preperiod is not admitted"),
    )
    calls: list[int] = []

    def repeat(value: Fraction, *_args: int) -> Fraction:
        calls.append(1)
        return value

    monkeypatch.setattr(rational, "radix_repeating_pair", repeat)
    assert _evaluate(Fraction(1, 6), 14, 2) == Fraction(1, 6)
    assert len(calls) == 8
