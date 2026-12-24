"""Real XOR observations remain checked and distinct from integer cuts."""

import json
from fractions import Fraction
from math import isqrt

import pytest

from number_compiler.api import NumberCompiler, PiOffset, XorRealValue
from number_compiler.api.cli import main
from number_compiler.arithmetic.fields.certified_pi import pi_scaled_floor
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from tests.api.test_xor_fixed_marker_band import finite_sheet_reference


def _independent_pi_bounds(terms: int) -> tuple[Fraction, Fraction]:
    def atan_bounds(q: int) -> tuple[Fraction, Fraction]:
        total = sum(
            (Fraction((-1) ** i, (2 * i + 1) * q ** (2 * i + 1)) for i in range(terms)),
            Fraction(0),
        )
        next_term = Fraction((-1) ** terms, (2 * terms + 1) * q ** (2 * terms + 1))
        return min(total, total + next_term), max(total, total + next_term)

    lo5, hi5 = atan_bounds(5)
    lo239, hi239 = atan_bounds(239)
    return 16 * lo5 - 4 * hi239, 16 * hi5 - 4 * lo239


def test_pi_prefix_is_bracketed_without_floats() -> None:
    low, high = _independent_pi_bounds(56)
    for digits in (0, 1, 8, 24, 48):
        scale = 8**digits
        lower = ((120 + low) * scale).__floor__()
        upper = ((120 + high) * scale).__floor__()
        assert lower == upper
        assert pi_scaled_floor(PiOffset(120), digits, 4096, lambda _: None) == lower
    with pytest.raises(BudgetExhausted):
        pi_scaled_floor(PiOffset(120), 24, 8, lambda _: None)


@pytest.mark.parametrize(
    ("multiplier", "integer", "fraction", "zero_from"),
    [
        (2, 277, "551633205051367512517517", 3),
        (3, 3751, "400656605402166551234270", 4),
    ],
)
def test_pi_real_oracle_checks_carries_and_integer_marker(
    multiplier: int, integer: int, fraction: str, zero_from: int
) -> None:
    value = NumberCompiler(shared_cache=False).xor_real(PiOffset(120), multiplier)
    assert isinstance(value, XorRealValue)
    high = value.high_support()
    assert high.integer_component == high.floor_value == integer
    assert high.zero_from_exponent == zero_from
    assert "".join(map(str, high.fractional_msd)) == fraction
    assert value.digit(-1) == int(fraction[0])
    assert value.digit(zero_from) == 0
    with pytest.raises(BudgetExhausted):
        NumberCompiler(shared_cache=False).xor_real(
            PiOffset(120), multiplier, max_work=10
        ).high_support()


@pytest.mark.parametrize("multiplier", (2, 3))
def test_nonzero_integer_part_is_not_reflected_before_source_binding(
    multiplier: int,
) -> None:
    real = Fraction(83 * 7 + 1, 7)  # integer octal 123, not octal 321
    reversed_integer = Fraction(209 * 7 + 1, 7)
    oracle = NumberCompiler(shared_cache=False).xor_real(real, multiplier)
    observed = oracle.band(-8, 16).digits
    assert observed == finite_sheet_reference(real, multiplier, -8, 16)
    assert observed != finite_sheet_reference(reversed_integer, multiplier, -8, 16)
    root = RootSeed(2, Fraction(83 * 83 + 2))
    approximation = Fraction(isqrt((83 * 83 + 2) * 8**256), 8**128)
    assert NumberCompiler(shared_cache=False).xor_real(root, multiplier).band(
        -8, 16
    ).digits == finite_sheet_reference(approximation, multiplier, -8, 16)


@pytest.mark.parametrize("family", ("2rev10", "5rev10", "2rev6", "reverse-add"))
def test_pi_seed_rejected_by_unrelated_families(
    family: str, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main(
            [family, "--seed", "120+pi", "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 2
    )
    capsys.readouterr()


def test_pi_finite_cut_and_exceptional_three_refuse(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                "xor2rev8",
                "--seed",
                "120+pi",
                "--nth",
                "2",
                "--xor-cut-places",
                "2",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 2
    )
    capsys.readouterr()
    with pytest.raises(ValueError, match="52/25"):
        NumberCompiler(shared_cache=False).xor_real(Fraction(1, 3), 3).high_support()
    assert (
        main(
            ["xor2rev8", "--seed", "120+pi", "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    assert json.loads(capsys.readouterr().out)["floor"] == "277"


@pytest.mark.parametrize("family", ("xor2rev8", "xor3rev8"))
def test_integer_root_and_fraction_keep_dynamic_width(
    family: str, capsys: pytest.CaptureFixture[str]
) -> None:
    packets: list[dict[str, object]] = []
    for seed in ("2", "2/1", "sqrt(4)"):
        assert (
            main(
                [family, "--seed", seed, "--nth", "2", "--format", "json"],
                shared_cache=False,
            )
            == 0
        )
        packets.append(json.loads(capsys.readouterr().out))
    assert packets[0] == packets[1] == packets[2]
    assert packets[0].get("scope") != "two_step_octal_real_digit_oracle"
