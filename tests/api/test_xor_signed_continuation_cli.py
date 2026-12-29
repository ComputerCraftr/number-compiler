"""Signed CLI bands for independently checked rational XOR continuations."""

import json
from fractions import Fraction

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler


def _octal_digits(value: Fraction, start: int, count: int) -> list[int]:
    digits: list[int] = []
    for coordinate in range(start, start + count):
        scale = 8 ** abs(coordinate)
        shifted = value * scale if coordinate >= 0 else value / scale
        digits.append((shifted.numerator // shifted.denominator) % 8)
    return digits


@pytest.mark.parametrize("start", (-3, -1, 0, 3, 30))
@pytest.mark.parametrize(
    ("family", "source", "multiplier", "result"),
    (
        ("xor2rev8", Fraction(1, 7), 2, Fraction(5, 7)),
        ("xor2rev8", Fraction(5, 7), 2, Fraction(5, 28)),
        ("xor3rev8", Fraction(1, 7), 3, Fraction(52, 7)),
    ),
)
def test_cli_signed_band_matches_each_checked_rational_return(
    family: str,
    source: Fraction,
    multiplier: int,
    result: Fraction,
    start: int,
    capsys: pytest.CaptureFixture[str],
) -> None:
    oracle = NumberCompiler(shared_cache=False).xor_real(
        source, multiplier, max_steps=4
    )
    assert oracle.next_rational() == result
    if source == Fraction(1, 7) and multiplier == 2:
        assert oracle.advance_rational(2) == Fraction(5, 28)
    assert (
        main(
            [
                family,
                "--seed",
                str(source),
                "--nth",
                "2",
                "--spatial-band-start",
                str(start),
                "--spatial-band-count",
                "8",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 0
    )
    band = json.loads(capsys.readouterr().out)["info"]["spatial.digit-band"]
    assert band["start"] == start
    assert band["digits"] == _octal_digits(result, start, 8)


def test_cli_continuation_requires_two_tick_scope_and_funded_work(
    capsys: pytest.CaptureFixture[str],
) -> None:
    base = [
        "xor2rev8",
        "--seed",
        "1/7",
        "--spatial-band-start",
        "-3",
        "--spatial-band-count",
        "8",
        "--format",
        "json",
    ]
    assert main([*base, "--nth", "4"], shared_cache=False) == 2
    assert "exactly two ticks" in capsys.readouterr().err
    assert (
        main([*base, "--nth", "2", "--xor-max-cut-work", "1"], shared_cache=False) == 2
    )
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
