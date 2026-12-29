"""Generic finite coprime cuts preserve physical source and guard authority."""

import json
from fractions import Fraction
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from tests.support.radix_physical_cut import literal_physical_cut


def _args(seed: str, radix: int, multiplier: int, cut: int = 12) -> list[str]:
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
        "1",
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


def test_all_coprime_pairs_find_bounded_literal_two_coefficient_source(
    capsys: pytest.CaptureFixture[str],
) -> None:
    from math import gcd

    checked = 0
    for radix in range(3, 17):
        for multiplier in range(2, radix):
            if gcd(radix, multiplier) != 1:
                continue
            found = False
            # This fixed search is over source rationals, not orbit states.
            # A successful CLI response supplies the source/width admission.
            for denominator in range(2, 33):
                if gcd(radix, denominator) != 1:
                    continue
                for numerator in range(1, min(denominator, 9)):
                    source = Fraction(numerator, denominator)
                    args = _args(str(source), radix, multiplier)
                    args[args.index("--continued-fraction-coefficients") + 1] = "2"
                    status = main(args, shared_cache=False)
                    captured = capsys.readouterr()
                    if status != 0:
                        continue
                    packet = json.loads(captured.out)
                    info = packet["info"]["arithmetic.continued-fraction"]
                    value = _literal(source, radix, multiplier, 12)
                    expected: list[int] = []
                    for _ in range(2):
                        coefficient = value.numerator // value.denominator
                        expected.append(coefficient)
                        remainder = value - coefficient
                        assert remainder != 0
                        value = 1 / remainder
                    assert info["complete"] and info["coefficients"] == expected
                    assert (info["radix"], info["multiplier"]) == (radix, multiplier)
                    assert info["work_used"] > 0
                    found = True
                    break
                if found:
                    break
            assert found, (radix, multiplier)
            checked += 1
    assert checked == 64
