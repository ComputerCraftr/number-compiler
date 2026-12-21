"""Exercise production source validation and public rational readouts."""

import json
from dataclasses import replace
from fractions import Fraction
from typing import cast

import pytest

from devtools.verification.rational_source_bridge import (
    RepeatingWitness,
    check_finite_marker,
    check_repeating_pair,
)
from number_compiler import NumberCompiler
from number_compiler.api.cli import main


@pytest.mark.parametrize(
    ("source", "witness"),
    [
        (Fraction(1, 7), RepeatingWitness(0, "", "142857", 1)),
        (Fraction(1, 6), RepeatingWitness(0, "1", "6", 4)),
        (Fraction(13, 11), RepeatingWitness(1, "", "18", 2)),
    ],
)
def test_repeating_witness_matches_public_api_and_cli(
    source: Fraction, witness: RepeatingWitness, capsys: pytest.CaptureFixture[str]
) -> None:
    checked = check_repeating_pair(source, witness, max_state_bits=4096)
    assert (
        NumberCompiler(shared_cache=False).nth_rational_double_reverse(source, 2)
        == checked
    )
    assert (
        main(["2rev10", "--seed", str(source), "--nth", "2", "--format", "json"]) == 0
    )
    assert Fraction(json.loads(capsys.readouterr().out)["value"]) == checked
    for invalid in (
        replace(witness, whole=witness.whole + 1),
        replace(witness, boundary=witness.boundary + 1),
        replace(witness, period=witness.period * 2),
        replace(witness, period="9" + witness.period[1:]),
    ):
        with pytest.raises(ValueError):
            check_repeating_pair(source, invalid, max_state_bits=4096)


def test_wrong_branch_refuses() -> None:
    with pytest.raises(ValueError):
        check_finite_marker(Fraction(1, 6), max_state_bits=4096)
    with pytest.raises(ValueError):
        check_repeating_pair(
            Fraction(1, 2), RepeatingWitness(0, "5", "0", 0), max_state_bits=4096
        )


def test_exact_digit_budget_and_prefix_mask_validation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from devtools.verification import rational_source_bridge as bridge

    witness = RepeatingWitness(0, "", "142857", 1)
    assert check_repeating_pair(Fraction(1, 7), witness, max_state_bits=24) == Fraction(
        37, 65
    )
    from number_compiler.sequences.double_reverse.rational import cut_prefix

    def wrong_mask(remainder: int, denominator: int, extent: int) -> tuple[int, int]:
        mask, boundary = cut_prefix(remainder, denominator, extent)
        return mask + 1, boundary

    monkeypatch.setattr(bridge, "cut_prefix", wrong_mask)
    with pytest.raises(AssertionError, match="prefix mask"):
        check_repeating_pair(
            Fraction(1, 6), RepeatingWitness(0, "1", "6", 4), max_state_bits=24
        )


@pytest.mark.parametrize("limit", [0, -1, True, 1.5])
def test_invalid_budget(limit: object) -> None:
    with pytest.raises((ValueError, TypeError)):
        check_repeating_pair(
            Fraction(1, 7),
            RepeatingWitness(0, "", "142857", 1),
            max_state_bits=cast(int, limit),
        )
