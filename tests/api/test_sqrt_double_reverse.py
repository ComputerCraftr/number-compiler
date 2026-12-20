"""Exact square-root sources use the two transported carry passes."""

import json
from fractions import Fraction
from typing import cast

import pytest

from number_compiler import NumberCompiler
from number_compiler.api.cli import main
from number_compiler.resources.budget_exhausted import BudgetExhausted


def _literal_pair(row: list[int]) -> list[int]:
    rightward: list[int] = []
    carry = 0
    for digit in row:
        carry, output = divmod(2 * digit + carry, 10)
        rightward.append(output)
    leftward: list[int] = []
    carry = 0
    for digit in reversed(rightward):
        carry, output = divmod(2 * digit + carry, 10)
        leftward.append(output)
    return leftward[::-1][1:-1]


def test_sqrt2_stencil_matches_literal_carries() -> None:
    root = Fraction(2)
    compiler = NumberCompiler(shared_cache=False)
    row = [
        int(digit) for digit in "0000000000141421356237309504880168872420969807856967"
    ]
    start = -10
    for pair in range(10):
        assert compiler.sqrt_double_reverse_band(
            root, 2 * pair, start, len(row)
        ) == tuple(row)
        row = _literal_pair(row)
        start += 1
    assert compiler.sqrt_double_reverse_band(Fraction(1, 2), 0, 1, 11) == (
        7,
        0,
        7,
        1,
        0,
        6,
        7,
        8,
        1,
        1,
        8,
    )


def test_sqrt_exact_cli_and_budget(capsys: pytest.CaptureFixture[str]) -> None:
    argv = [
        "2rev10",
        "--seed",
        "sqrt(2)",
        "--nth",
        "2",
        "--format",
        "json",
        "--info",
        "spatial.digit-band",
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "16",
    ]
    assert main(argv) == 0
    packet = json.loads(capsys.readouterr().out)
    assert packet["value"] is None
    band = packet["info"]["spatial.digit-band"]
    assert band["coordinate"] == "radix_relative_left_to_right"
    assert "".join(map(str, band["digits"])) == "5656852071294162"
    assert main([*argv, "--max-output-bits", "1"]) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
    assert NumberCompiler(shared_cache=False).sqrt_double_reverse_band(
        Fraction(2), 2, 0, 17
    ) == tuple(map(int, "56568520712941623"))


def test_sqrt_window_refuses_square_odd_tick_or_too_much_work() -> None:
    compiler = NumberCompiler(shared_cache=False)
    with pytest.raises(ValueError, match="perfect-square"):
        compiler.sqrt_double_reverse_band(Fraction(1, 4), 2, 0, 1)
    with pytest.raises(ValueError, match="even physical tick"):
        compiler.sqrt_double_reverse_band(Fraction(2), 1, 0, 1)
    with pytest.raises(BudgetExhausted, match="work limit"):
        compiler.sqrt_double_reverse_band(Fraction(2), 2, 0, 8, max_work=17)


def test_no_float_coercion_or_partial_budget_packet(
    capsys: pytest.CaptureFixture[str],
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    with pytest.raises(ValueError, match="Fraction"):
        compiler.sqrt_double_reverse_band(cast(Fraction, 2.0), 2, 0, 1)
    with pytest.raises(ValueError, match="Fraction"):
        compiler.nth_rational_double_reverse(cast(Fraction, 0.5), 2)
    args = [
        "2rev10",
        "--seed",
        "sqrt(2)",
        "--nth",
        "2",
        "--format",
        "json",
        "--info",
        "spatial.digit-band",
        "--spatial-band-count",
        "16",
    ]
    for option, cap in (
        ("--max-steps", "1"),
        ("--max-state-bits", "71"),
        ("--max-output-bits", "63"),
    ):
        assert main([*args, option, cap]) == 2
        packet = json.loads(capsys.readouterr().out)
        assert packet["status"] == "budget_exhausted"
        assert "value" not in packet and "info" not in packet
