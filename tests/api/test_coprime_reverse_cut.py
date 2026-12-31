"""Generic finite coprime cuts preserve physical source and guard authority."""

import json
from fractions import Fraction
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from tests.support.radix_physical_cut import (
    coprime_geometries,
    literal_period_four_cut,
    literal_physical_cut,
)


def _args(
    seed: str, radix: int, multiplier: int, cut: int = 12, *, coefficients: int = 1
) -> list[str]:
    return [
        "coprime-reverse-cut",
        "--seed",
        seed,
        "--radix",
        str(radix),
        "--multiplier",
        str(multiplier),
        "--nth",
        "2",
        "--no-value",
        "--info",
        "arithmetic.continued-fraction",
        "--continued-fraction-source-digits",
        str(cut),
        "--continued-fraction-coefficients",
        str(coefficients),
        "--continued-fraction-physical-cut",
        str(cut),
        "--continued-fraction-max-work",
        "1000000000",
        "--format",
        "json",
    ]


def _literal(source: Fraction, radix: int, multiplier: int, cut: int) -> Fraction:
    first = literal_physical_cut(source, radix, multiplier, cut)
    # The source owner admits only an integer-bearing first cut.
    assert first >= 1
    integer = first * radix**cut
    assert integer.denominator == 1
    digits = integer.numerator
    second = 0
    while digits:
        digits, digit = divmod(digits, radix)
        second = radix * second + digit
    return Fraction(multiplier * second, radix**cut)


@pytest.mark.parametrize(
    ("radix", "multiplier", "seed"),
    ((10, 3, "1/7"), (8, 3, "1/5"), (16, 3, "2/5"), (12, 5, "1/5"), (5, 2, "1/3")),
)
def test_coprime_cut_cli_matches_literal_and_source(
    radix: int, multiplier: int, seed: str, capsys: pytest.CaptureFixture[str]
) -> None:
    args = _args(seed, radix, multiplier)
    assert main(args, shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    info = packet["info"]["arithmetic.continued-fraction"]
    value = _literal(Fraction(seed), radix, multiplier, 12)
    assert packet["family"] == "coprime-reverse-cut"
    assert (info["radix"], info["multiplier"]) == (radix, multiplier)
    assert info["coefficients"] == [value.numerator // value.denominator]
    assert info["topology"] == "finite_radix_cut_phase"
    assert info["work_used"] > 0


def test_coprime_cut_rejects_unfunded_or_unsupported_before_source(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with patch(
        "number_compiler.arithmetic.fields.backward_radix.paired_rational_radix_source"
    ) as acquire:
        for radix, multiplier, seed in (
            (10, 4, "1/7"),
            (10, 10, "1/7"),
            (17, 3, "1/7"),
            (10, 3, "1/2"),
            (10, 3, "2"),
            (10, 3, "sqrt(1/2)"),
        ):
            assert main(_args(seed, radix, multiplier), shared_cache=False) == 2
            assert capsys.readouterr().err
        args = _args("1/7", 10, 3)
        args[args.index("--continued-fraction-max-work") + 1] = "1"
        assert main(args, shared_cache=False) == 2
        assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
        for flag in ("--radix", "--multiplier"):
            args = _args("1/7", 10, 3)
            index = args.index(flag)
            del args[index : index + 2]
            assert main(args, shared_cache=False) == 2
            assert capsys.readouterr().err
        args = _args("1/7", 10, 3)
        args[args.index("--nth") + 1] = "4"
        assert main(args, shared_cache=False) == 2
        assert capsys.readouterr().err
        acquire.assert_not_called()


def test_coprime_cut_keeps_upper_tail_and_refuses_unmarked_scalar(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(_args("4/3", 10, 3, 6), shared_cache=False) == 3
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["endpoint_side"] == "upper" and info["coefficients"] == []
    assert (
        main(
            [
                "coprime-reverse-cut",
                "--seed",
                "1",
                "--radix",
                "10",
                "--multiplier",
                "3",
                "--nth",
                "2",
            ],
            shared_cache=False,
        )
        == 2
    )
    assert capsys.readouterr().err


def test_coprime_geometry_admits_exact_bounded_pair_set() -> None:
    from math import gcd

    from number_compiler.arithmetic.contracts.coprime_radix import CoprimeRadix

    count = 0
    for radix in range(3, 17):
        for multiplier in range(2, radix):
            if gcd(radix, multiplier) == 1:
                geometry = CoprimeRadix(radix, multiplier)
                assert (geometry.radix, geometry.multiplier) == (radix, multiplier)
                count += 1
            else:
                with pytest.raises(ValueError, match="coprime"):
                    CoprimeRadix(radix, multiplier)
    assert count == 64


@pytest.mark.parametrize(("radix", "multiplier"), coprime_geometries())
def test_coprime_period_four_cut(
    radix: int, multiplier: int, capsys: pytest.CaptureFixture[str]
) -> None:
    seed = Fraction(1, radix**2 + 1)
    value, width, expected = literal_period_four_cut(radix, multiplier)
    assert value == _literal(seed, radix, multiplier, 8)
    args = _args(str(seed), radix, multiplier, 8, coefficients=2)
    assert main(args, shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["complete"] and info["coefficients"] == expected
    assert (info["radix"], info["multiplier"]) == (radix, multiplier)
    assert info["first_width"] == width and info["phase"] == 0
    assert info["first_side"] == "below" and info["work_used"] > 0


def test_phase_lower_integer_yields_certified_first_coefficient(
    capsys: pytest.CaptureFixture[str],
) -> None:
    # The source-issued first result is 1.08; the phase bracket for its
    # fixed-width second reversal is [24, 24.3].
    args = _args("7/11", 10, 3, 2)
    assert main(args, shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["coefficients"] == [24] and info["complete"]
    args[args.index("--continued-fraction-coefficients") + 1] = "2"
    assert main(args, shared_cache=False) == 3
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["coefficients"] == [24] and not info["complete"]


def test_terminating_phase_at_final_source_digit_matches_finite(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for mode in ("phase", "finite"):
        args = _args("1/100", 10, 3, 2, coefficients=2)
        args += ["--continued-fraction-cut-mode", mode]
        assert main(args, shared_cache=False) == 0
        packet = json.loads(capsys.readouterr().out)
        info = packet["info"]["arithmetic.continued-fraction"]
        assert info["coefficients"] == [0, 11] and info["complete"]
        assert info["first_width"] == 0
        if mode == "finite":
            assert info["source_width"] == 0


@pytest.mark.parametrize(("radix", "multiplier"), coprime_geometries())
def test_terminating_phase_exact_transient_for_all_coprime_geometries(
    radix: int,
    multiplier: int,
    capsys: pytest.CaptureFixture[str],
) -> None:
    source = Fraction(1, radix**2)
    first = literal_physical_cut(source, radix, multiplier, 2)
    second = literal_physical_cut(first, radix, multiplier, 2)
    assert first == Fraction(multiplier, radix)
    assert second == Fraction(multiplier**2, radix**2)
    args = _args(str(source), radix, multiplier, 2, coefficients=2)
    args += ["--continued-fraction-cut-mode", "phase"]
    assert main(args, shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["coefficients"] == [0, radix**2 // multiplier**2]
    assert info["complete"] and info["first_width"] == 0
    assert (info["preperiod"], info["period_length"]) == (2, 1)
    assert info["endpoint_side"] == "lower"


def test_early_phase_charges_period_and_keeps_integer_boundary_side(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = _args("1/6", 8, 3, 2) + ["--continued-fraction-cut-mode", "phase"]
    assert main(args, shared_cache=False) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
    args[args.index("--continued-fraction-source-digits") + 1] = "3"
    with patch(
        "number_compiler.arithmetic.fields.backward_radix.paired_rational_radix_source"
    ) as acquire:
        for flag, cap in (
            ("--continued-fraction-max-source-digits", "2"),
            ("--max-state-bits", "32"),
        ):
            assert main([*args, flag, cap], shared_cache=False) == 2
            assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
        acquire.assert_not_called()
    assert main(args, shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["source_digits"] == 3 and info["cut"] == 2
    assert (info["preperiod"], info["period_length"], info["phase"]) == (1, 2, 1)
    assert info["first_width"] == 0 and info["first_side"] == "below"
    assert info["coefficients"] == [1] and info["endpoint_side"] == "upper"


def test_finite_cut_admits_exact_fitting_state_at_cap(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = _args("1", 3, 2, 1)
    args += ["--continued-fraction-cut-mode", "finite", "--max-state-bits", "64"]
    args[args.index("--nth") + 1] = "41"
    assert main(args, shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    info = packet["info"]["arithmetic.continued-fraction"]
    assert packet["index"] == info["ticks"] == 41
    assert info["coefficients"] == [2_598_158_746_562_209_066]
    assert info["complete"]
    args[args.index("--nth") + 1] = "42"
    assert main(args, shared_cache=False) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"


def test_phase_reservation_preserves_remainder_bound_and_source_cap(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = _args("2/14", 10, 3, 2)
    args += ["--continued-fraction-cut-mode", "phase", "--max-state-bits", "4096"]
    digits = args.index("--continued-fraction-source-digits") + 1
    args[digits] = "5"
    assert main(args, shared_cache=False) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
    args[digits] = "7"
    assert main(args, shared_cache=False) == 0
    expected = json.loads(capsys.readouterr().out)["info"][
        "arithmetic.continued-fraction"
    ]
    assert expected["period_length"] == 6 and expected["coefficients"] == [9]
    args[digits] = "512"
    with patch(
        "number_compiler.arithmetic.fields.backward_radix.paired_rational_radix_source"
    ) as acquire:
        capped = [*args, "--continued-fraction-max-source-digits", "511"]
        assert main(capped, shared_cache=False) == 2
        assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
        acquire.assert_not_called()
    assert main(args, shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info == {**expected, "source_digits": 512}


def test_phase_refuses_short_transient_before_tail_work(
    capsys: pytest.CaptureFixture[str],
) -> None:
    # 1/28 has two transient decimal digits and a six-digit period. The
    # period reservation must not extend a one-digit physical cut.
    args = _args("1/28", 10, 3, 1)
    args[args.index("--continued-fraction-source-digits") + 1] = "8"
    with patch(
        "number_compiler.arithmetic.fields.backward_radix.forward_radix_residue",
        side_effect=AssertionError("unusable phase acquired its residue"),
    ):
        assert (
            main([*args, "--continued-fraction-cut-mode", "phase"], shared_cache=False)
            == 2
        )
        assert "cut must cover the preperiod" in capsys.readouterr().err
    assert (
        main(
            [*_args("1/28", 10, 3, 1), "--continued-fraction-cut-mode", "finite"],
            shared_cache=False,
        )
        == 0
    )
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["coefficients"] == [0]
