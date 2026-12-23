"""Check the installed arithmetic source contract and ordinary CLI outputs."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from contextlib import redirect_stdout
from hashlib import sha256
from importlib.resources import files
from io import StringIO
from itertools import pairwise
from pathlib import Path
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.sequences.antihydra import (
    mahler_carry_quotient,
    mahler_finite_safety,
)
from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm


def _forbidden_safety(*_args: object, **_kwargs: object) -> None:
    raise AssertionError("ordinary integer value requested fractional safety")


def check_installed_contract(rows: list[list[int]]) -> None:
    asset = files("number_compiler").joinpath("kernels/antihydra_arithmetic_v1.json")
    payload = asset.read_bytes()
    assert sha256(payload).hexdigest() == (
        "41b1dea2d4b7a4195b6b1c8bfa4f3e64d64959458552df0f923ee5d3b84f4d77"
    )
    assert json.loads(payload) == {
        "version": 1,
        "family": "antihydra",
        "source": 8,
        "ledger": 0,
        "step": "H+H//2",
        "excess_offset": 8,
        "centered_offset": 1,
        "index": "arithmetic",
    }
    environment = os.environ.copy()
    commands = (
        [sys.executable, "-B", "-I", "-m", "number_compiler"],
        [str(Path(sys.executable).with_name("number-compiler"))],
    )
    for index, source in rows:
        for command in commands:
            process = subprocess.run(
                command + ["antihydra", "--nth", str(index), "--format", "json"],
                capture_output=True,
                text=True,
                check=True,
                env=environment,
            )
            packet = json.loads(process.stdout)
            # This historical label counts arithmetic indices. A matching
            # physical return requires the independent ledger admission.
            assert packet["index_unit"] == "macro_returns_after_startup"
            assert (packet["family"], packet["index"], packet["value"]) == (
                "antihydra",
                index,
                str(source),
            )
    # Execute the installed CLI owner in this interpreter so the guards can
    # prove that the integer entry point does not open fractional safety.
    with (
        patch.object(mahler_finite_safety, "certify_finite_safety", _forbidden_safety),
        patch.object(
            mahler_carry_quotient,
            "root_safety_from_authenticated_image",
            _forbidden_safety,
        ),
        patch.object(AntihydraArithmeticTerm, "finite_safety_guard", _forbidden_safety),
    ):
        for index, source in (rows[0], rows[1], rows[7], rows[-1]):
            captured = StringIO()
            with redirect_stdout(captured):
                assert main(["antihydra", "--nth", str(index), "--format", "json"]) == 0
            packet = json.loads(captured.getvalue())
            assert (packet["family"], packet["index"], packet["value"]) == (
                "antihydra",
                index,
                str(source),
            )
    for (index, source), (next_index, next_source) in pairwise(rows):
        if next_index == index + 1:
            excess, centered = source - 8, source - 1
            assert next_source - 8 == 3 * excess // 2 + 4
            assert next_source - 1 == (3 * centered + 1) // 2
    # Blank startup, both parity branches, and the separately certified return.
    for index, h, ledger, left, right, head in (
        (0, 8, 0, 5, 6, 1),
        (1, 12, 2, 27, 31, 4),
        (3, 27, 6, 201, 218, 17),
        (4, 40, 5, 445, 474, 29),
    ):
        for command in commands:
            process = subprocess.run(
                command
                + [
                    "antihydra",
                    "--nth",
                    str(index),
                    "--info",
                    "temporal.clock",
                    "--format",
                    "json",
                ],
                capture_output=True,
                text=True,
                check=True,
                env=environment,
            )
            packet = json.loads(process.stdout)
            assert packet["value"] == str(h)
            clock = packet["info"]["temporal.clock"]
            assert clock["completed_returns"] == index
            assert clock["halted"] is False
            fields = clock["value"]
            assert tuple(
                fields[field] for field in ("h", "ledger", "left", "right", "head")
            ) == (
                h,
                ledger,
                left,
                right,
                head,
            )
            assert fields["physical_ticks"] == left + right
    for command in commands:
        process = subprocess.run(
            command + ["antihydra", "--nth", "-1"],
            capture_output=True,
            text=True,
            check=False,
            env=environment,
        )
        assert process.returncode == 2


if __name__ == "__main__":
    check_installed_contract(json.load(sys.stdin))
