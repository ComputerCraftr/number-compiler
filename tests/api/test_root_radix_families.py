"""Exact root windows use the existing radix-marked source owner."""

import json
from fractions import Fraction
from math import isqrt

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.resources.budget_exhausted import BudgetExhausted


@pytest.mark.parametrize(
    ("family", "radix", "multiplier"),
    (
        (FamilyId.FIVE_REVERSE, 10, 5),
        (FamilyId.TWO_REVERSE_SIX, 6, 2),
        (FamilyId.THREE_REVERSE_SIX, 6, 3),
        (FamilyId.TWO_REVERSE_FOURTEEN, 14, 2),
    ),
)
def test_root_window_matches_two_pass_digits(
    family: FamilyId, radix: int, multiplier: int, capsys: pytest.CaptureFixture[str]
) -> None:
    source = isqrt(2 * radix**120)
    row = [0] * 61
    for index in range(60, -1, -1):
        source, row[index] = divmod(source, radix)
    compiler = NumberCompiler(shared_cache=False)
    for pair in range(4):
        if pair:
            right = [
                (multiplier * row[i]) % radix + (multiplier * row[i - 1]) // radix
                for i in range(1, len(row))
            ]
            row = [
                (multiplier * right[i]) % radix + (multiplier * right[i + 1]) // radix
                for i in range(len(right) - 1)
            ]
        expected = tuple(row[8 - pair : 18 - pair])
        assert (
            compiler.root_reverse_band(Fraction(2), 2, 2 * pair, 8, 10, family)
            == expected
        )
        assert (
            main(
                [
                    family.value,
                    "--seed",
                    "sqrt(2)",
                    "--nth",
                    str(2 * pair),
                    "--spatial-band-start",
                    "8",
                    "--spatial-band-count",
                    "10",
                    "--format",
                    "json",
                ],
                shared_cache=False,
            )
            == 0
        )
        packet = json.loads(capsys.readouterr().out)
        assert packet["family"] == family.value
        assert tuple(packet["info"]["spatial.digit-band"]["digits"]) == expected


@pytest.mark.parametrize("family", ("5rev10", "2rev6", "3rev6", "2rev14"))
def test_root_cli_perfect_power_and_refusals(
    family: str, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main([family, "--seed", "root(3,1/8)", "--nth", "2"], shared_cache=False) == 0
    )
    perfect = capsys.readouterr().out
    assert NumberCompiler(shared_cache=False).nth_root_reverse(
        Fraction(1, 8), 3, 2, FamilyId(family)
    ) == NumberCompiler(shared_cache=False).nth_rational_reverse(
        Fraction(1, 2), 2, FamilyId(family)
    )
    assert main([family, "--seed", "1/2", "--nth", "2"], shared_cache=False) == 0
    assert capsys.readouterr().out == perfect
    flags = [
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "8",
        "--format",
        "json",
    ]
    assert (
        main([family, "--seed", "root(3,2)", "--nth", "2", *flags], shared_cache=False)
        == 0
    )
    assert (
        main([family, "--seed", "sqrt(2)", "--nth", "1", *flags], shared_cache=False)
        == 2
    )
    assert (
        main(
            [
                family,
                "--seed",
                "sqrt(2)",
                "--nth",
                "2",
                "--max-state-bits",
                "2",
                *flags,
            ],
            shared_cache=False,
        )
        == 2
    )
    assert (
        main(
            [
                family,
                "--seed",
                "sqrt(2)",
                "--nth",
                "2",
                "--spatial-band-start",
                "0",
                "--spatial-band-count",
                "4097",
            ],
            shared_cache=False,
        )
        == 2
    )
    with pytest.raises(SystemExit) as invalid_degree:
        main([family, "--seed", "root(0,2)", "--nth", "2"], shared_cache=False)
    assert invalid_degree.value.code == 2
    assert (
        main(
            [
                family,
                "--seed",
                "sqrt(2)",
                "--nth",
                "2",
                "--max-radix-work",
                "1",
                *flags,
            ],
            shared_cache=False,
        )
        == 2
    )


def test_root_window_work_budget_before_allocation() -> None:
    with pytest.raises(BudgetExhausted):
        NumberCompiler(shared_cache=False).root_reverse_band(
            Fraction(2), 3, 2, 0, 5, FamilyId.TWO_REVERSE_SIX, max_work=1
        )


@pytest.mark.parametrize(("delta", "digits"), ((-1, [1, 4, 5]), (1, [0, 0, 3])))
def test_sixth_radix_threshold(
    delta: int, digits: list[int], capsys: pytest.CaptureFixture[str]
) -> None:
    # The irrational neighbours collapse to the same binary64 approximation.
    source = Fraction(2**60 + delta, 9 * 2**60)
    args = ["3rev6", "--nth", "2", "--seed"]
    band = [
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "3",
        "--format",
        "json",
    ]
    assert main([*args, f"root(2,{source})", *band], shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    assert packet["info"]["spatial.digit-band"]["digits"] == digits
    assert packet["output_base"] == 6


def test_sixth_radix_exact_threshold(capsys: pytest.CaptureFixture[str]) -> None:
    args = ["3rev6", "--nth", "2", "--seed", "root(2,1/9)"]
    assert main(args, shared_cache=False) == 0
    assert capsys.readouterr().out.strip() == "1/2"
