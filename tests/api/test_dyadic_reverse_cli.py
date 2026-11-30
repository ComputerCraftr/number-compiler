from __future__ import annotations

import json

import pytest

from number_compiler.api import cli
from tests.support.observation_views import information_only_view


@pytest.mark.parametrize(
    ("family", "seed", "ticks", "residue"),
    [
        ("2rev10", 1, 313, 261606),
        ("5rev10", 111221913710, 14, 105028),
        ("reverse-add", 196, 39, 143016),
    ],
)
def test_dyadic_projection(
    family: str, seed: int, ticks: int, residue: int, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        cli.main(
            [
                family,
                "--seed",
                str(seed),
                "--nth",
                str(ticks),
                "--no-value",
                "--format",
                "json",
                "--info",
                "arithmetic.modular",
                "--arithmetic-modular-kind",
                "dyadic",
            ]
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)
    packet = information_only_view(result, "arithmetic.modular", "dyadic")
    assert packet["modulus"] == 1 << 18
    assert packet["residue"] == residue


def test_q19_dyadic_and_mod99_views_coexist(capsys: pytest.CaptureFixture[str]) -> None:
    assert (
        cli.main(
            [
                "reverse-add",
                "--seed",
                "196",
                "--nth",
                "39",
                "--no-value",
                "--format",
                "json",
                "--info",
                "arithmetic.modular",
                "--arithmetic-modular-kind",
                "dyadic",
                "--arithmetic-modular-kind",
                "residue",
                "--arithmetic-dyadic-bits",
                "5",
            ]
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)
    dyadic = information_only_view(result, "arithmetic.modular", "dyadic")
    predictive = information_only_view(result, "arithmetic.modular", "residue")
    assert dyadic["residue"] == 143016 % 32
    assert predictive["target_mod99"] == 11
