"""Installed xor3 source-to-shrink controls with an independent literal oracle."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    assert_budget_refusal,
    console_command,
    installed_interpreter,
)

pytestmark = pytest.mark.validation

# This exact physical predecessor advances to 3. The final carry changes
# the reflection origin before the two requested later endpoints.
_PREDECESSOR = "1165" + "7" * 1017 + "1230"
_FIRST_ABSOLUTE_TICK = 1755
_REFERENCE = ((1052, 250231398), (1045, 385867762))
_RESIDUE_MODULUS = 1_000_000_007


def _literal_step(value: int) -> int:
    reflected = int(format(value, "o")[::-1], 8)
    return value ^ (3 * reflected)


def _independent_endpoints() -> tuple[int, int]:
    predecessor = int(_PREDECESSOR, 8)
    value = _literal_step(predecessor)
    assert value == 3
    for _ in range(_FIRST_ABSOLUTE_TICK - 1):
        value = _literal_step(value)
    first = value
    second = _literal_step(first)
    for result, (width, residue) in zip((first, second), _REFERENCE, strict=True):
        assert len(format(result, "o")) == width
        assert result % _RESIDUE_MODULUS == residue
    return first, second


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_physical_entry_and_shrinking_reflection(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    endpoint = _independent_endpoints()
    predecessor = int(_PREDECESSOR, 8)
    entry = subprocess.run(
        console_command(
            python,
            "xor3rev8",
            "--seed",
            str(predecessor),
            "--nth",
            "1",
            "--max-fallback-steps",
            "1",
            "--max-state-bits",
            "4096",
            "--output-base",
            "8",
        ),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    assert entry.stdout.strip() == "3"
    for offset, (value, (width, _)) in enumerate(
        zip(endpoint, _REFERENCE, strict=True)
    ):
        absolute = _FIRST_ABSOLUTE_TICK + offset
        expected = format(value, "o")[::-1]
        # Seed 3 begins at the predecessor's physical tick 1. Both queries
        # must select the same digits using their own physical tick counts.
        for seed, index in ((predecessor, absolute), (3, absolute - 1)):
            run = subprocess.run(
                console_command(
                    python,
                    "xor3rev8",
                    "--seed",
                    str(seed),
                    "--nth",
                    str(index),
                    "--no-value",
                    "--max-fallback-steps",
                    str(absolute),
                    "--max-state-bits",
                    "4096",
                    "--info",
                    "spatial.digit-band",
                    "--info",
                    "metrics",
                    "--spatial-band-count",
                    str(width),
                    "--format",
                    "json",
                ),
                env=installed_environment(),
                cwd=tmp_path,
                capture_output=True,
                text=True,
                timeout=30,
                check=True,
            )
            packet = json.loads(run.stdout)
            assert packet["info"]["spatial.digit-band"]["digits"] == expected
            work = dict(
                packet["info"]["metrics"]["execution_metrics"]["construction"][
                    "xor_rev8_work"
                ]
            )
            assert work["literal_steps"] == index
            assert work["literal_endpoints"] == 1

    common = (
        "xor3rev8",
        "--seed",
        str(predecessor),
        "--nth",
        str(_FIRST_ABSOLUTE_TICK),
        "--no-value",
        "--info",
        "spatial.digit-band",
        "--format",
        "json",
    )
    for cap, value, reason in (
        ("--max-fallback-steps", _FIRST_ABSOLUTE_TICK - 1, "--max-fallback-steps"),
        ("--max-state-bits", predecessor.bit_length(), "--max-state-bits"),
    ):
        refused = subprocess.run(
            console_command(python, *common, cap, str(value)),
            env=installed_environment(),
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        assert_budget_refusal(refused, reason)
