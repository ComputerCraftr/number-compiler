"""The fixed-period route is bounded and preserves the incumbent fallback."""

import json
import subprocess
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
from typing import Literal, NoReturn, cast

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import open_period_fixed, rational
from tests.support.installed_wheel_fixture import fixture_command, installed_interpreter


def _unexpected_integer(*_args: int) -> NoReturn:
    pytest.fail("unexpected finite marker")


def _unexpected_pair(*_args: object) -> NoReturn:
    pytest.fail("chronological fallback")


def _bad_length(*_args: int) -> tuple[bool, int, int, int, int]:
    return True, 13, 0, 0, 0


def _forged_fixed(*_args: int) -> tuple[bool, int, int, int, int]:
    return True, 1, 0, 0, 0


def _forged_length(*_args: int) -> tuple[bool, int, int, int, int]:
    return True, 3, 0, 0, 0


def _evaluate(seed: Fraction, radix: int, multiplier: int, bits: int = 128) -> Fraction:
    return rational.evaluate_radix_rational(
        seed,
        16,
        radix,
        multiplier,
        max_steps=16,
        max_bits=bits,
        integer_owner=_unexpected_integer,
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
        _unexpected_pair,
    )
    assert _evaluate(Fraction(2, 3), 14, 2) == Fraction(2, 3)
    assert entries == [(2, 3, 14, 2)]


def test_bad_fixed_descriptor_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_fixed_point=_bad_length),
    )
    with pytest.raises(ValueError, match="native response"):
        open_period_fixed.admitted_fixed_period(Fraction(2, 3), 14, 2, rational._next)  # pyright: ignore[reportPrivateUsage]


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
    module = reflected_multiply_module()
    kernel = getattr(module, "open_period_fixed_point", None)
    if not callable(kernel):
        pytest.skip("native fixed-period issuer is not installed")
    result = kernel(value.numerator, value.denominator, radix, multiplier)
    assert type(result) is tuple
    result = cast(tuple[object, ...], result)
    assert type(result[1]) is int
    assert result[0] is True and 1 <= result[1] <= 12 and result[2:] == (0, 0, 0)
    assert rational.radix_repeating_pair(value, radix, multiplier, 128) == value
    changed = kernel(value.numerator + 1, value.denominator, radix, multiplier)
    assert type(changed) is tuple
    changed = cast(tuple[object, ...], changed)
    assert changed[0] is False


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
            integer_owner=_unexpected_integer,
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

    original = rational.radix_repeating_pair

    def repeat(value: Fraction, base: int, factor: int, bits: int) -> Fraction:
        calls.append(1)
        return original(value, base, factor, bits)

    monkeypatch.setattr(rational, "radix_repeating_pair", repeat)
    assert _evaluate(Fraction(1, 6), 14, 2) == Fraction(29982937, 100842)
    assert len(calls) == 8


def test_coherent_forged_fixed_claim_is_rejected(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_fixed_point=_forged_fixed),
    )
    with pytest.raises(ValueError, match="checked carry field"):
        open_period_fixed.admitted_fixed_period(
            Fraction(3, 5),
            6,
            2,
            rational._next,  # pyright: ignore[reportPrivateUsage]
        )


def test_forged_period_length_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_fixed_point=_forged_length),
    )
    with pytest.raises(ValueError, match="source return"):
        open_period_fixed.admitted_fixed_period(
            Fraction(2, 3),
            14,
            2,
            rational._next,  # pyright: ignore[reportPrivateUsage]
        )


def test_real_native_entry_via_api_and_cli(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.api.cli import main
    from number_compiler.api.number_api import NumberCompiler
    from number_compiler.arithmetic.contracts.family_identity import FamilyId

    module = reflected_multiply_module()
    kernel = getattr(module, "open_period_fixed_point", None)
    if not callable(kernel):
        pytest.skip("native fixed-period issuer is not installed")
    entries: list[tuple[object, ...]] = []
    source_steps: list[int] = []
    source_step = rational._next  # pyright: ignore[reportPrivateUsage]

    def traced(*args: int) -> object:
        result: object = kernel(*args)
        assert type(result) is tuple
        checked = cast(tuple[object, ...], result)
        entries.append(checked)
        return checked

    def source(remainder: int, denominator: int, radix: int) -> tuple[int, int]:
        source_steps.append(remainder)
        return source_step(remainder, denominator, radix)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", "1")
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_fixed_point=traced),
    )
    monkeypatch.setattr(rational, "_next", source)
    monkeypatch.setattr(
        rational,
        "radix_repeating_pair",
        _unexpected_pair,
    )
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_reverse(
        Fraction(2, 3), 16, FamilyId.TWO_REVERSE_FOURTEEN
    ) == Fraction(2, 3)
    assert (
        main(
            [FamilyId.TWO_REVERSE_FOURTEEN.value, "--seed", "2/3", "--nth", "16"],
            shared_cache=False,
        )
        == 0
    )
    assert capsys.readouterr().out.strip() == "2/3"
    assert entries == [(True, 2, 0, 0, 0), (True, 2, 0, 0, 0)]
    assert source_steps == [2, 1, 2, 1]


def test_fixed_admission_boundary_preserves_cap_and_work(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = Fraction(2, 3)
    source_calls: list[int] = []
    native_calls: list[int] = []
    original = rational._next  # pyright: ignore[reportPrivateUsage]

    def source(remainder: int, denominator: int, radix: int) -> tuple[int, int]:
        source_calls.append(remainder)
        return original(remainder, denominator, radix)

    def native(*_args: int) -> tuple[bool, int, int, int, int]:
        native_calls.append(1)
        return True, 2, 0, 0, 0

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", "1")
    monkeypatch.setattr(rational, "_next", source)
    monkeypatch.setattr(
        open_period_fixed,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_fixed_point=native),
    )
    assert _evaluate(seed, 14, 2, 127) == seed
    assert len(source_calls) == 2 and native_calls == []
    source_calls.clear()
    assert _evaluate(seed, 14, 2, 128) == seed
    assert source_calls == [2, 1] and native_calls == [1]


def test_real_fixed_binding_rejects_unsigned_aliases() -> None:
    module = reflected_multiply_module()
    kernel = getattr(module, "open_period_fixed_point", None)
    if not callable(kernel):
        pytest.skip("native fixed-period issuer is not installed")
    with pytest.raises(OverflowError):
        kernel((1 << 64) + 2, 3, 14, 2)
    with pytest.raises(OverflowError):
        kernel(-1, 3, 14, 2)
    with pytest.raises(OverflowError):
        kernel(2, 3, (1 << 64) + 14, 2)
    with pytest.raises(TypeError):
        kernel(True, 3, 14, 2)


def test_stationary_pair_stops_after_checked_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", raising=False)
    calls: list[Fraction] = []
    original = rational.radix_repeating_pair

    def checked(value: Fraction, radix: int, multiplier: int, bits: int) -> Fraction:
        calls.append(value)
        return original(value, radix, multiplier, bits)

    monkeypatch.setattr(rational, "radix_repeating_pair", checked)
    assert _evaluate(Fraction(2, 3), 14, 2) == Fraction(2, 3)
    assert calls == [Fraction(2, 3)]
    calls.clear()
    assert _evaluate(Fraction(1, 3), 14, 2) != Fraction(1, 3)
    assert calls[0] == Fraction(1, 3)
    assert len(calls) > 1


def test_stationary_route_checks_original_budget(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", raising=False)
    monkeypatch.setattr(rational, "radix_repeating_pair", _unexpected_pair)
    with pytest.raises(BudgetExhausted, match="radix-marked state"):
        _evaluate(Fraction(2, 3), 14, 2, bits=1)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    ("family", "seed", "digits"),
    (("2rev6", "4/31", 6), ("3rev6", "12/31", 6), ("2rev14", "2/3", 2)),
)
def test_installed_stationary_pair(
    mode: Literal["native", "pure"], family: str, seed: str, digits: int, tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    env = installed_environment()
    env.pop("NUMBER_COMPILER_EXPERIMENTAL_OPEN_FIXED", None)
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    result = subprocess.run(
        fixture_command(
            python,
            fixture,
            "rational-return",
            family,
            "--seed",
            seed,
            "--nth",
            "1000000",
            "--max-steps",
            "1000000",
            "--format",
            "json",
        ),
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    assert json.loads(result.stdout)["value"] == seed
    (record,) = (
        line for line in result.stderr.splitlines() if line.startswith("RETURN_WORK ")
    )
    assert json.loads(record.removeprefix("RETURN_WORK ")) == {
        "pairs": 1,
        "digits": digits,
    }
