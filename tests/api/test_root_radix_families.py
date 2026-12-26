"""Exact root windows use the existing radix-marked source owner."""

import json
from fractions import Fraction
from math import isqrt
from typing import NoReturn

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


def _forbid_real_window(*_args: object, **_kwargs: object) -> NoReturn:
    pytest.fail("output budget must reject before source acquisition")


def _check_output_threshold(
    args: list[str],
    required: int,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    with monkeypatch.context() as context:
        context.setattr(NumberCompiler, "root_reverse_band", _forbid_real_window)
        assert (
            main([*args, "--max-output-bits", str(required - 1)], shared_cache=False)
            == 2
        )
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
    assert main([*args, "--max-output-bits", str(required)], shared_cache=False) == 0


@pytest.mark.parametrize(
    ("family", "radix", "expected"),
    [
        ("2rev6", 6, [5, 3, 3]),
        ("3rev6", 6, [3, 0, 5]),
        ("2rev10", 10, [5, 6, 5]),
        ("5rev10", 10, [5, 3, 5]),
        ("2rev14", 14, [5, 7, 2]),
    ],
)
def test_real_window_output_budget_uses_actual_radix(
    family: str,
    radix: int,
    expected: list[int],
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = [
        family,
        "--seed",
        "sqrt(2)",
        "--nth",
        "2",
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "3",
        "--format",
        "json",
    ]
    required = 3 * radix.bit_length()

    _check_output_threshold(args, required, monkeypatch, capsys)
    assert (
        json.loads(capsys.readouterr().out)["info"]["spatial.digit-band"]["digits"]
        == expected
    )


@pytest.mark.parametrize("family", ["2rev6", "3rev6"])
def test_implicit_pi_window_uses_same_radix_budget(
    family: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    # 120+pi has a nine-place default integer envelope and 16 fractional places.
    required = 25 * (6).bit_length()
    args = [family, "--seed", "120+pi", "--nth", "2", "--format", "json"]

    _check_output_threshold(args, required, monkeypatch, capsys)
    band = json.loads(capsys.readouterr().out)["info"]["spatial.digit-band"]
    assert (band["start"], len(band["digits"])) == (-8, 25)


@pytest.mark.parametrize("family", ["2rev6", "3rev6", "2rev10", "5rev10", "2rev14"])
@pytest.mark.parametrize("root,canonical", [("sqrt(4)", "2"), ("sqrt(4/9)", "2/3")])
@pytest.mark.parametrize("budget", [1, 16])
def test_collapsed_root_retains_canonical_implicit_budget(
    family: str,
    root: str,
    canonical: str,
    budget: int,
    capsys: pytest.CaptureFixture[str],
) -> None:
    results: list[tuple[int, str, str]] = []
    for seed in (root, canonical):
        code = main(
            [
                family,
                "--seed",
                seed,
                "--nth",
                "2",
                "--format",
                "json",
                "--max-output-bits",
                str(budget),
            ],
            shared_cache=False,
        )
        output = capsys.readouterr()
        results.append((code, output.out, output.err))
    assert results[0] == results[1]


@pytest.mark.parametrize(
    "family", [FamilyId.TWO_REVERSE_SIX, FamilyId.THREE_REVERSE_SIX]
)
def test_real_window_executor_uses_same_radix_budget(
    family: FamilyId,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    from number_compiler.api.cli_types import PresentationOptions
    from number_compiler.api.observation_types import OutputFormat
    from number_compiler.api.rational_double_reverse_cli import (
        SquareRootDoubleReverseRequest,
        execute_square_root_double_reverse,
    )

    def request(cap: int) -> SquareRootDoubleReverseRequest:
        return SquareRootDoubleReverseRequest(
            Fraction(2),
            2,
            PresentationOptions(format=OutputFormat.JSON, max_output_bits=cap),
            4096,
            4096,
            0,
            3,
            family=family,
        )

    with monkeypatch.context() as context:
        context.setattr(NumberCompiler, "root_reverse_band", _forbid_real_window)
        with pytest.raises(BudgetExhausted, match="digit band exceeds"):
            execute_square_root_double_reverse(request(8), shared_cache=False)
    assert execute_square_root_double_reverse(request(9), shared_cache=False) == 0
    assert (
        len(json.loads(capsys.readouterr().out)["info"]["spatial.digit-band"]["digits"])
        == 3
    )
