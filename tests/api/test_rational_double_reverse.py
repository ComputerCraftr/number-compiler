"""User-visible exact even-tick output on noninteger 2rev10 sources."""

import json
from fractions import Fraction

import pytest

from number_compiler import DoubleReverseTermQuery, NumberCompiler
from number_compiler.api.cli import main


@pytest.mark.parametrize(
    ("seed", "outputs"),
    [
        ("1/7", ["1/7", "37/65", "36/455", "449/4550", "7951/45500", "5676/11375"]),
        ("1/3", ["1/3", "4/3", "16/3", "23/15", "623/150", "24623/1500"]),
        (
            "13/11",
            ["13/11", "249/55", "886/55", "24539/550", "48528/275", "2683141/5500"],
        ),
    ],
)
def test_repeating_oracle(seed: str, outputs: list[str]) -> None:
    compiler = NumberCompiler(shared_cache=False)
    for pair, expected in enumerate(outputs):
        assert compiler.nth_rational_double_reverse(
            Fraction(seed), 2 * pair
        ) == Fraction(expected)


def test_finite_radix_marker_matches_marked_integer_orbit() -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_double_reverse(Fraction(1, 2), 2) == Fraction(1, 5)
    assert compiler.nth_rational_double_reverse(Fraction(1, 4), 2) == Fraction(401, 50)
    for word in (1, 5, 25, 2525252515, 1001):
        seed = Fraction(word, 10**8)
        for ticks in range(0, 10, 2):
            value = compiler.nth(DoubleReverseTermQuery(ticks, seed=word))
            assert compiler.nth_rational_double_reverse(seed, ticks) == Fraction(
                value, 10**8
            )


def test_public_cli_decimal_rational_integer_and_typed_budget(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(["2rev10", "--seed", "25", "--nth", "1"]) == 0
    assert capsys.readouterr().out.strip() == "104"
    assert main(["2rev10", "--seed", "0.5", "--nth", "2"]) == 0
    assert capsys.readouterr().out.strip() == "1/5"
    argv = ["2rev10", "--seed", "1/7", "--nth", "2", "--format", "json"]
    assert main(argv) == 0
    assert json.loads(capsys.readouterr().out)["value"] == "37/65"
    for flag, bound in (
        ("--max-state-bits", "23"),
        ("--max-steps", "1"),
        ("--max-output-bits", "1"),
    ):
        assert main([*argv, flag, bound]) == 2
        assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
    assert main(["2rev10", "--seed", "1/7", "--nth", "1"]) == 2
    assert "even physical tick" in capsys.readouterr().err
    assert (
        main(["2rev10", "--seed", "1/7", "--nth", "2", "--info", "temporal.clock"]) == 2
    )
    assert "value queries" in capsys.readouterr().err
