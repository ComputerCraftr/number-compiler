"""Resource refusal must never publish a partial exact result."""

import json
from typing import Never

import pytest

from number_compiler.api import cli
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.budget_exhausted import BudgetExhausted


@pytest.mark.parametrize(
    "error", [BudgetExhausted("work limit"), BlockContextBudgetExceeded("node limit")]
)
def test_typed_budget_refusal(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    error: Exception,
) -> None:
    def refuse(*args: object, **kwargs: object) -> Never:
        raise error

    monkeypatch.setattr(cli, "_execute", refuse)
    assert cli.main(["collatz", "--seed", "3", "--nth", "1", "--format", "json"]) == 2
    output = capsys.readouterr()
    assert json.loads(output.out) == {
        "status": "budget_exhausted",
        "error": {"message": str(error)},
    }
    assert output.err == ""
    assert cli.main(["collatz", "--seed", "3", "--nth", "1"]) == 2
    output = capsys.readouterr()
    assert output.out == ""
    assert str(error) in output.err


def test_parse_index_budget_and_invalid_flags(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        cli.main(
            [
                "collatz",
                "--seed",
                "3",
                "--nth",
                "4096",
                "--max-index-bits",
                "8",
                "--format",
                "json",
            ]
        )
        == 2
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["status"] == "budget_exhausted"
    with pytest.raises(SystemExit) as exc:
        cli.main(
            ["collatz", "--seed", "3", "--nth", "1", "--bogus", "--format", "json"]
        )
    assert exc.value.code == 2
    assert capsys.readouterr().out == ""
