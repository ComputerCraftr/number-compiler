"""The projected F6 character reaches the ordinary primality CLI demand."""

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.power_numbers.certificate import (
    FERMAT_SIX_JOINT_CHARACTER_METHOD,
)


def test_fermat_six_primality_demand_uses_joint_character(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                "fermat",
                "--nth",
                "6",
                "--no-value",
                "--info",
                "number-theory.primality",
                "--format",
                "json",
            ]
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)["info"]["number-theory.primality"]
    assert result["status"] == "composite"
    assert result["method"] == FERMAT_SIX_JOINT_CHARACTER_METHOD
    assert result["factor_witness"] is None
