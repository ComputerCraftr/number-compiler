"""Cold commands must not construct unrelated family runtime modules."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest


@pytest.mark.parametrize(
    "arguments",
    [
        ["--list-families"],
        ["antihydra", "--help"],
        ["fermat", "--nth", "0"],
        ["mersenne", "--nth", "1"],
        ["prime", "--nth", "0"],
        ["antihydra", "--nth", "64"],
        ["reverse-add", "--seed", "196", "--nth", "4"],
        ["collatz", "--nth", "4", "--seed", "27"],
        ["fermat", "--nth", "0", "--no-value", "--info", "number-theory.primality"],
        ["mersenne", "--nth", "11", "--no-value", "--info", "number-theory.factor"],
        ["antihydra", "--nth", "64", "--no-value", "--info", "metrics"],
    ],
)
def test_cold_cli_does_not_import_unrequested_runtime_work(
    arguments: list[str],
) -> None:
    script = str(
        Path(__file__).resolve().parents[2]
        / "tests/support/subprocess_probes/cold_cli_does_not_import_unrequested_runtime_work.py"
    )
    completed = subprocess.run(
        [sys.executable, script, json.dumps(arguments)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert completed.returncode == 0, completed.stderr


def test_public_facades_keep_export_identity_without_eager_resolution() -> None:
    script = str(
        Path(__file__).resolve().parents[2]
        / "tests/support/subprocess_probes/public_facades_keep_export_identity_without_eager_resolution.py"
    )
    completed = subprocess.run(
        [sys.executable, script],
        capture_output=True,
        text=True,
        check=False,
    )
    assert completed.returncode == 0, completed.stderr
