"""Installed CLI controls for exact source-owned octal two-cycles."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command, installed_interpreter

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("seed_text", ("122353", "1223530", "122025253353"))
def test_installed_periodic_width_read_and_refusal(
    mode: Literal["native", "pure"], seed_text: str, tmp_path: Path
) -> None:
    seed = int(seed_text, 8)
    # Both lengths are distinct and both outputs remain bounded for huge index.
    index = 2**4096 + 17
    value = seed
    if index & 1:
        value ^= 3 * int(seed_text[::-1], 8)
    expected = format(value, "o")[::-1]
    command = (
        "xor3rev8",
        "--seed",
        str(seed),
        "--nth",
        str(index),
        "--no-value",
        "--max-fallback-steps",
        "0",
        "--max-index-bits",
        "8192",
        "--info",
        "spatial.digit-band",
        "--info",
        "metrics",
        "--spatial-band-count",
        str(len(expected)),
        "--format",
        "json",
    )
    result = subprocess.run(
        console_command(installed_interpreter(mode), *command),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(result.stdout)
    assert packet["info"]["spatial.digit-band"]["digits"] == expected
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"]
    )
    assert work["periodic_admissions"] == 1
    assert work["periodic_source_digits"] == len(seed_text.rstrip("0"))
    assert work["periodic_band_digits"] == len(expected)
    assert "literal_steps" not in work

    # The intermediate extension must fit even when the requested phase
    # would otherwise fit in the smaller physical width.
    if seed_text[-1] != "0":
        refused = subprocess.run(
            console_command(
                installed_interpreter(mode),
                *command,
                "--max-state-bits",
                str(seed.bit_length()),
            ),
            env=installed_environment(),
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        assert refused.returncode == 2
