"""Check the installed arithmetic opening and its exact optional fallback."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import integer_source_grammar
from number_compiler.sequences.antihydra.arithmetic_images import (
    AntihydraArithmeticImageWorkspace,
)

FLAG = "NUMBER_COMPILER_ENABLE_ANTIHYDRA_BINARY_SOURCE"


def _request(index: int, *, enabled: bool) -> dict[str, object]:
    env = os.environ.copy()
    env.pop(FLAG, None)
    if enabled:
        env[FLAG] = "1"
    process = subprocess.run(
        [
            str(Path(sys.executable).with_name("number-compiler")),
            "antihydra",
            "--nth",
            str(index),
            "--format",
            "json",
            "--info",
            "metrics",
        ],
        env=env,
        text=True,
        capture_output=True,
        check=True,
        timeout=10,
    )
    packet = string_keyed_mapping(json.loads(process.stdout))
    assert packet is not None
    return dict(packet)


def _family_work(packet: dict[str, object]) -> dict[str, object]:
    info = string_keyed_mapping(packet["info"])
    assert info is not None
    metrics = string_keyed_mapping(info["metrics"])
    assert metrics is not None
    execution = string_keyed_mapping(metrics["execution_metrics"])
    assert execution is not None
    family_work = execution["family_work"]
    assert is_object_list(family_work)
    for raw in family_work:
        row = string_keyed_mapping(raw)
        if row is not None and row.get("counter_prefix") == "antihydra_arithmetic":
            return dict(row)
    raise AssertionError("Antihydra arithmetic work was not published")


def _no_steps(_self: object, _source: int, width: int, _scratch: object) -> tuple[()]:
    if width:
        raise AssertionError("opened a covered chronological source step")
    return ()


def _refuse(*_args: object, **_kwargs: object) -> None:
    raise BlockContextBudgetExceeded("injected opening source capacity refusal")


def check(rows: list[list[int]]) -> None:
    expected: dict[int, int] = {index: value for index, value in rows}
    for index in (3, 4, 7):
        baseline, admitted = (
            _request(index, enabled=False),
            _request(index, enabled=True),
        )
        baseline_work, admitted_work = _family_work(baseline), _family_work(admitted)
        baseline.pop("info")
        admitted.pop("info")
        assert baseline == admitted
        assert admitted["value"] == str(expected[index])
        if index == 4:
            baseline_actions = baseline_work.get("run_actions")
            assert type(baseline_actions) is int and baseline_actions > 0
            assert admitted_work.get("run_actions", 0) == 0
    captured = StringIO()
    actual = integer_source_grammar.opening_odd_run_value
    ledgers: list[ResourceLedger] = []

    def count(
        ledger: ResourceLedger, scratch: RunArithmeticWorkspace, returns: int
    ) -> int | None:
        ledgers.append(ledger)
        return actual(ledger, scratch, returns)

    with (
        patch.dict(os.environ, {FLAG: "1"}),
        patch.object(AntihydraArithmeticImageWorkspace, "punctured_steps", _no_steps),
        patch.object(integer_source_grammar, "opening_odd_run_value", count),
        redirect_stdout(captured),
    ):
        assert main(["antihydra", "--nth", "4", "--format", "json"]) == 0
    assert json.loads(captured.getvalue())["value"] == str(expected[4])
    assert len(ledgers) == 1
    assert ledgers[0].counters["antihydra_opening_binary_actions"] == 1
    assert ledgers[0].counters["antihydra_opening_binary_ticks"] == 4

    captured = StringIO()
    with (
        patch.dict(os.environ, {FLAG: "1"}),
        patch.object(integer_source_grammar, "_center", _refuse),
        redirect_stdout(captured),
    ):
        assert main(["antihydra", "--nth", "4", "--format", "json"]) == 0
    assert json.loads(captured.getvalue())["value"] == str(expected[4])


if __name__ == "__main__":
    check(json.load(sys.stdin))
