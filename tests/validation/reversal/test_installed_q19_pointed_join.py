"""Installed source-bound first-birth guard and ordered readout."""

import json
import os
import subprocess
from typing import cast

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command
from tests.support.reference_arithmetic import literal_reverse_add


@pytest.mark.validation
@pytest.mark.parametrize(("index", "evaluated"), ((23, 3), (12, 1)))
def test_installed_source_transfer_contracts_the_pointed_first_birth(
    index: int, evaluated: int
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires a fresh installed wheel")
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS"] = "1"
    args = console_command(
        python,
        "reverse-add",
        "--seed",
        "196",
        "--nth",
        str(index),
        "--no-value",
        "--info",
        "temporal.matrix",
        "--temporal-matrix-kind",
        "source-transfer",
        "--temporal-matrix-pair-depth",
        "2",
        "--temporal-matrix-steps",
        "2",
        "--info",
        "metrics",
        "--format",
        "json",
    )
    run = subprocess.run(args, env=env, capture_output=True, text=True, timeout=15)
    assert run.returncode == 0, run.stderr
    packet = cast(dict[str, object], json.loads(run.stdout))
    info = cast(dict[str, object], packet["info"])
    matrix = cast(dict[str, object], info["temporal.matrix"])
    metrics = cast(dict[str, dict[str, dict[str, object]]], info["metrics"])
    counters = dict(
        cast(
            list[tuple[str, int]],
            metrics["execution_metrics"]["observations"]["reverse_quotient_work"],
        )
    )
    assert counters["q19_birth_guard_contracted_rows"] == 1
    assert counters["q19_birth_guard_evaluated_rows"] == evaluated
    assert matrix["source_width_growth"] == [1, 0]
    assert matrix["future_q19_roots_constructed"] is False
    source = str(literal_reverse_add(196, index))
    target = str(literal_reverse_add(196, index + 2))
    if index == 12:
        assert source == "60744805"
    assert matrix["source_pair"] == [int(source[-3]), int(source[2])]
    endpoints = cast(list[list[int]], matrix["conditional_endpoint_pairs"])
    assert [int(target[-3]), int(target[2])] in endpoints

    refused = args.copy()
    if index == 12:
        env.pop("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS")
    else:
        refused[refused.index("--temporal-matrix-steps") + 1] = "7"
    miss = subprocess.run(refused, env=env, capture_output=True, text=True, timeout=15)
    assert miss.returncode == 2
    assert not miss.stdout
    assert "no certified K-digit carry phase" in miss.stderr
