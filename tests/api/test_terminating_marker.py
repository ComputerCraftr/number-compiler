"""Public finite marker readouts, including zero and removed trailing zeros."""

import json
from fractions import Fraction

import pytest

from devtools.verification.rational_source_bridge import check_finite_marker
from number_compiler import DoubleReverseTermQuery, NumberCompiler
from number_compiler.api.cli import main


@pytest.mark.parametrize("literal", ["0", "0.5", "0.0500", "1.250", "12.0005"])
def test_cli_finite_marker_orbit(
    literal: str, capsys: pytest.CaptureFixture[str]
) -> None:
    seed = Fraction(literal)
    denominator = seed.denominator
    places = 0
    while 10**places % denominator:
        places += 1
    scale = 10**places
    integer = seed.numerator * (scale // denominator)
    assert check_finite_marker(seed, max_state_bits=4096) == (integer, scale)
    compiler = NumberCompiler(shared_cache=False)
    for tick in (0, 2, 4, 6):
        expected = Fraction(
            compiler.nth(DoubleReverseTermQuery(tick, seed=integer)), scale
        )
        assert compiler.nth_rational_double_reverse(seed, tick) == expected
        assert (
            main(["2rev10", "--seed", literal, "--nth", str(tick), "--format", "json"])
            == 0
        )
        assert Fraction(str(json.loads(capsys.readouterr().out)["value"])) == expected


def test_odd_tick_rejected_for_fraction(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["2rev10", "--seed", "0.500", "--nth", "1"]) == 2
    assert "even physical tick" in capsys.readouterr().err


@pytest.mark.parametrize(("literal", "expected"), [("1/6", "67/150"), ("1/7", "37/65")])
def test_repeating_pair(
    literal: str, expected: str, capsys: pytest.CaptureFixture[str]
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_double_reverse(Fraction(literal), 2) == Fraction(
        expected
    )
    assert main(["2rev10", "--seed", literal, "--nth", "2", "--format", "json"]) == 0
    assert Fraction(str(json.loads(capsys.readouterr().out)["value"])) == Fraction(
        expected
    )
