"""Exact finite root cuts use the fixed physical marker, not a backward stream."""

import json
from fractions import Fraction
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from tests.support.assertions import assert_json_budget_refusal
from tests.support.radix_physical_cut import literal_physical_cut


def _args(radicand: int, radix: int, multiplier: int, cut: int = 8) -> list[str]:
    return [
        "coprime-reverse-cut",
        "--seed",
        f"sqrt({radicand})",
        "--radix",
        str(radix),
        "--multiplier",
        str(multiplier),
        "--nth",
        "2",
        "--no-value",
        "--info",
        "arithmetic.continued-fraction",
        "--continued-fraction-physical-cut",
        str(cut),
        "--continued-fraction-source-digits",
        str(cut),
        "--continued-fraction-coefficients",
        "2",
        "--continued-fraction-max-work",
        "1000000000",
        "--format",
        "json",
    ]


def _floor_root(value: int) -> int:
    low, high = 0, value + 1
    while low + 1 < high:
        middle = (low + high) // 2
        if middle * middle <= value:
            low = middle
        else:
            high = middle
    return low


@pytest.mark.parametrize(
    ("radix", "multiplier"), ((5, 2), (8, 3), (10, 3), (12, 5), (16, 3))
)
def test_root_cut_cli_matches_independent_fixed_width_literal(
    radix: int, multiplier: int, capsys: pytest.CaptureFixture[str]
) -> None:
    cut = 8
    scale = radix**cut
    root = _floor_root(2 * scale * scale)
    assert root * root < 2 * scale * scale < (root + 1) ** 2
    source = Fraction(root, scale)
    first = literal_physical_cut(source, radix, multiplier, cut)
    assert first >= 1
    value = literal_physical_cut(first, radix, multiplier, cut)
    from number_compiler.arithmetic.fields.quadratic_physical_cut import (
        QuadraticCutCFSource,
    )

    issued = QuadraticCutCFSource(2, radix, multiplier, cut, 4096, 1_000_000_000)
    assert issued.bracket(cut) == (value, value)
    assert issued.issued is not None and issued.issued.value == value
    expected: list[int] = []
    for _ in range(2):
        digit = value.numerator // value.denominator
        expected.append(digit)
        remainder = value - digit
        assert remainder
        value = 1 / remainder
    assert main(_args(2, radix, multiplier), shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["coefficients"] == expected
    assert info["topology"] == "finite_quadratic_radix_cut"
    assert info["source_width"] == 1 and info["first_width"] >= 1
    assert info["endpoint_side"] == "exact" and info["work_used"] > 0


def test_root_cut_preflights_and_refuses_ambiguous_markers(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with patch(
        "number_compiler.arithmetic.fields.quadratic_physical_cut.certified_scaled_floor"
    ) as floor:
        for option in ("work", "state"):
            args = _args(2, 5, 2)
            if option == "work":
                args[args.index("--continued-fraction-max-work") + 1] = "1"
            else:
                args.extend(["--max-state-bits", "20"])
            assert main(args, shared_cache=False) == 2
            assert_json_budget_refusal(capsys)
        args = _args(2, 5, 2)
        args[args.index("--continued-fraction-coefficients") + 1] = "0"
        status = main(args, shared_cache=False)
        packet = json.loads(capsys.readouterr().out)
        info = packet["info"]["arithmetic.continued-fraction"]
        assert (status, info["work_used"], info["first_width"]) == (0, 0, None)
        floor.assert_not_called()
    assert main(_args(7, 5, 2, 3), shared_cache=False) == 2
    assert "no integer marker" in capsys.readouterr().err
    assert main(_args(4, 5, 2), shared_cache=False) == 2
    assert "square radicands" in capsys.readouterr().err


def test_registered_decimal_family_uses_the_same_explicit_cut(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = _args(2, 10, 3)
    args[0] = "2rev10"
    for flag in ("--radix", "--multiplier"):
        index = args.index(flag)
        del args[index : index + 2]
    assert main(args, shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    assert packet["family"] == "2rev10"
    info = packet["info"]["arithmetic.continued-fraction"]
    assert info["radix"] == 10 and info["multiplier"] == 2
    assert info["topology"] == "finite_quadratic_radix_cut"
