"""Finite seed windows are independent of ledger and individual tail requests."""

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)


@pytest.mark.parametrize(
    "depth,bits", [(1, 1), (2, 1), (3, 3), (6, 4), (9, 5), (12, 10)]
)
def test_complete_positive_range(
    depth: int, bits: int, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main(
            [
                "antihydra",
                "--nth",
                str(depth),
                "--no-value",
                "--info",
                "safety.seed-range",
                "--seed-bits",
                str(bits),
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"]["safety.seed-range"]
    assert packet["seeds"] == [
        i
        for i in range(1, 1 << bits)
        if not MahlerJointFutureAction.from_source_prefix(i, depth).guard.empty
    ]
    assert packet["candidate_tests"] == packet["positive_count"] + 1


@pytest.mark.parametrize(
    "args",
    [
        ["safety.seed-range"],
        ["safety.seed-range", "--seed-bits", "4"],
        ["safety.seed-range", "--seed-bits", "3", "--max-observer-terms", "7"],
        ["safety.seed-range", "--seed-bits", "3", "--max-output-bits", "11"],
        ["arithmetic.borrow-span", "--borrow-cut", "4095"],
        ["arithmetic.borrow-span", "--borrow-width", "3", "--max-output-bits", "22"],
        ["safety.ledger", "--seed-bits", "3"],
    ],
)
def test_range_and_port_limits(
    args: list[str], capsys: pytest.CaptureFixture[str]
) -> None:
    assert main(["antihydra", "--nth", "3", "--no-value", "--info", *args]) == 2
    assert not capsys.readouterr().out


@pytest.mark.parametrize("option", ["--seed=3", "--seed"])
def test_range_rejects_source_override(
    option: str, capsys: pytest.CaptureFixture[str]
) -> None:
    args = [
        "antihydra",
        "--nth",
        "3",
        "--no-value",
        "--info",
        "safety.seed-range",
        option,
    ]
    if option == "--seed":
        args.append("3")
    with pytest.raises(SystemExit) as rejected:
        main(args)
    assert rejected.value.code == 2
    captured = capsys.readouterr()
    assert "--seed" in captured.err and not captured.out


def test_large_count_uses_sparse_join_without_range_output(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "66",
                "--no-value",
                "--info",
                "safety.seed-count",
                "--seed-bits",
                "44",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"]["safety.seed-count"]
    assert packet["positive_count"] == 156135
    assert packet["candidate_tests"] == 156136
    assert packet["charged_units"] == packet["setup_branches"] + packet["window_tests"]
    assert packet["charged_units"] <= 1_000_000
    assert "seeds" not in packet
