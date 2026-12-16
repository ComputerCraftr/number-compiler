"""Source-bound Hermite carry observations at the public Collatz seam."""

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.collatz.execution.block_power import PoweredCollatzTerm

SEED = str((1 << 128) - 1)
BASE = [
    "collatz",
    "--seed",
    SEED,
    "--nth",
    "0",
    "--no-value",
    "--info",
    "temporal.carry-hermite",
    "--temporal-hermite-demands",
    "1,134,2,134",
    "--temporal-hermite-start",
    "4",
    "--temporal-hermite-stride-log",
    "4",
    "--temporal-hermite-levels",
    "1",
    "--temporal-hermite-order",
    "2",
    "--format",
    "json",
]


@pytest.mark.parametrize("sigma", (1, -1))
def test_hermite_receives_source_without_joint_cocycle(
    sigma: int, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def forbid(_term: PoweredCollatzTerm) -> None:
        pytest.fail("carry Hermite constructed the joint cocycle")

    monkeypatch.setattr(PoweredCollatzTerm, "prepare_joint_cocycle", forbid)
    assert main([*BASE, "--temporal-hermite-sigma", str(sigma)]) == 0
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.carry-hermite"]
    assert packet["demands"] == [[1, 134], [2, 134]]
    assert (packet["selected"], packet["hermite"], packet["sigma"]) == (0, 4, sigma)
    assert packet["normalized_source"] == int(SEED)


def test_joint_information_preserves_bellman(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                *BASE,
                "--info",
                "temporal.carry-bellman",
                "--temporal-bellman-horizon",
                "2",
            ]
        )
        == 0
    )
    info = json.loads(capsys.readouterr().out)["info"]
    assert info["temporal.carry-hermite"]["hermite"] == 4
    assert info["temporal.carry-bellman"]["normalized_horizon"] == 2
    assert info["temporal.carry-bellman"]["normalized_source"] == int(SEED)


@pytest.mark.parametrize("index", ("1", "2"))
def test_unfinished_or_even_source_refuses(
    index: str, capsys: pytest.CaptureFixture[str]
) -> None:
    args = BASE.copy()
    args[args.index("--nth") + 1] = index
    assert main(args) == 2
    assert capsys.readouterr().err


@pytest.mark.parametrize("demands", ("1,134,2", "8,134", "1,-1"))
def test_invalid_port_or_cut_refuses(
    demands: str, capsys: pytest.CaptureFixture[str]
) -> None:
    args = BASE.copy()
    args[args.index("--temporal-hermite-demands") + 1] = demands
    assert main(args) == 2
    assert capsys.readouterr().err


def test_noncanonical_section_refuses(capsys: pytest.CaptureFixture[str]) -> None:
    args = BASE.copy()
    args[args.index("--temporal-hermite-start") + 1] = "17"
    args[args.index("--temporal-hermite-order") + 1] = "32"
    assert main(args) == 2
    assert "canonical" in capsys.readouterr().err


@pytest.mark.parametrize(("sigma", "expected"), ((-1, 6), (1, 2)))
def test_sign_changes_weighted_result(
    sigma: int, expected: int, capsys: pytest.CaptureFixture[str]
) -> None:
    args = BASE.copy()
    args[args.index("--temporal-hermite-demands") + 1] = "1,128,2,128"
    args[args.index("--temporal-hermite-start") + 1] = "1"
    args[args.index("--temporal-hermite-order") + 1] = "0"
    assert main([*args, "--temporal-hermite-sigma", str(sigma)]) == 0
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.carry-hermite"]
    assert packet["hermite"] == expected
