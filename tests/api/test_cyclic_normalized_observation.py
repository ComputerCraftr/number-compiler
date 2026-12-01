"""Public normalized residues are scoped to source-certified cyclic cuts."""

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.sequences.collatz.carry_boundary.border_harmonic_ring import (
    ConstantTail6305Ring,
)


@pytest.mark.parametrize("steps", (1, 11, 13))
def test_collatz_normalized_residue_uses_source_without_projecting_term(
    steps: int, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    # The motif 1,0,0,1 has gain 9 and offset 11. Use the exact 13-bit inlet.
    modulus = 1 << 13
    source = 11 * pow(7, -1, modulus) % modulus
    source += (3 - source) * pow(modulus, -1, 5) % 5 * modulus
    expected = source
    for _ in range(steps):
        expected = (3 * expected + 1) // 2 if expected % 2 else expected // 2

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("cyclic cut evaluated the endpoint")

    monkeypatch.setattr(NumberCompiler, "project", forbidden)
    monkeypatch.setattr(ConstantTail6305Ring, "endpoint", forbidden)
    assert (
        main(
            [
                "collatz",
                "--seed",
                str(source),
                "--nth",
                "0",
                "--no-value",
                "--info",
                "arithmetic.normalized-residue",
                "--arithmetic-normalized-steps",
                str(steps),
                "--arithmetic-normalized-bits",
                "11",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"][
        "arithmetic.normalized-residue"
    ]
    assert packet["value"] == expected % (1 << 11)
    assert (packet["steps"], packet["step_unit"]) == (steps, "normalized-collatz")


@pytest.mark.parametrize(("steps", "status"), ((3, 0), (4, 3)))
def test_mahler_reports_the_centered_readout_and_fails_closed(
    steps: int, status: int, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "0",
                "--info",
                "arithmetic.normalized-residue",
                "--arithmetic-normalized-steps",
                str(steps),
                "--format",
                "json",
            ]
        )
        == status
    )
    output = json.loads(capsys.readouterr().out)
    assert output["value"] == "8"
    packet = output["info"]["arithmetic.normalized-residue"]
    assert packet["step_unit"] == "centered-mahler"
    if status == 0:
        assert packet["value"] == 26
    else:
        assert packet["status"] == "unknown" and "value" not in packet
