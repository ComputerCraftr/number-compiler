"""Check the source-bound constant run through an installed 2rev10 CLI."""

from __future__ import annotations

import json
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from typing import Never
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.arithmetic.automata.slp import BimachineSLPProjector
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse import constant_source


def _forbid(*_args: object, **_kwargs: object) -> Never:
    raise AssertionError("a constant source opened the decimal transducer")


def _call(seed: str, bits: int) -> tuple[int, str, str, dict[str, int]]:
    counts: dict[str, int] = {}
    original = ResourceLedger.bump

    def counted(self: ResourceLedger, key: str, amount: int = 1) -> None:
        counts[key] = counts.get(key, 0) + amount
        original(self, key, amount)

    stdout, stderr = StringIO(), StringIO()
    with (
        patch.object(ResourceLedger, "bump", counted),
        redirect_stdout(stdout),
        redirect_stderr(stderr),
    ):
        status = main(
            [
                "2rev10",
                "--seed",
                seed,
                "--nth",
                "1",
                "--max-state-bits",
                str(bits),
                "--format",
                "json",
            ],
            shared_cache=False,
        )
    return status, stdout.getvalue(), stderr.getvalue(), counts


def main_fixture() -> None:
    seed = "5" * 128
    with (
        patch.object(BimachineSLPProjector, "forward", _forbid),
        patch.object(BimachineSLPProjector, "apply", _forbid),
    ):
        status, output, error, counters = _call(seed, 1024)
    assert status == 0 and not error
    assert json.loads(output)["value"] == str(2 * int(seed))
    assert counters["double_reverse_constant_run_applications"] == 1
    assert 1 <= counters["double_reverse_constant_run_carry_evaluations"] <= 2
    assert counters.get("double_reverse_spatial_transducer_applications", 0) == 0

    changed = "3" * 64 + "4" + "3" * 63
    with patch.object(constant_source, "constant_run", _forbid):
        status, output, error, counters = _call(changed, 1024)
    assert status == 0 and not error
    assert json.loads(output)["value"] == str(2 * int(changed[::-1]))
    assert counters.get("double_reverse_constant_run_applications", 0) == 0
    assert counters["double_reverse_spatial_transducer_applications"] == 1

    tight = "9" * 64
    status, output, error, counters = _call(tight, int(tight).bit_length())
    refusal = json.loads(output)
    assert status == 2 and not error
    assert refusal["status"] == "budget_exhausted"
    assert "budget" in refusal["error"]["message"].lower()
    assert counters.get("double_reverse_constant_run_applications", 0) == 0


if __name__ == "__main__":
    main_fixture()
