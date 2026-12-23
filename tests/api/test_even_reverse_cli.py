"""Registered ordinary even-radix families use the bounded physical owner."""

import json

import pytest

from number_compiler.api.cli import main


@pytest.mark.parametrize(
    ("family", "tick", "expected"),
    (("2rev6", 8, 326), ("3rev6", 12, int("143510424133", 6)), ("2rev14", 4, 16)),
)
def test_registered_value(
    family: str, tick: int, expected: int, capsys: pytest.CaptureFixture[str]
) -> None:
    assert main([family, "--seed", "1", "--nth", str(tick)], shared_cache=False) == 0
    assert int(capsys.readouterr().out) == expected


def test_json_family_and_physical_index(capsys: pytest.CaptureFixture[str]) -> None:
    assert (
        main(
            ["3rev6", "--seed", "1", "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["family"] == "3rev6"
    assert packet["index"] == 2
    assert packet["value"] == "9"


@pytest.mark.parametrize(
    "args",
    (
        ("2rev6", "--seed", "-1", "--nth", "1"),
        ("3rev6", "--seed", "1", "--nth", "-1"),
        ("2rev14", "--seed", "1", "--nth", "1", "--max-state-bits", "1"),
        ("3rev6", "--seed", "1", "--nth", "2", "--max-steps", "1"),
    ),
)
def test_invalid_and_budget_requests(args: tuple[str, ...]) -> None:
    assert main(list(args), shared_cache=False) == 2
