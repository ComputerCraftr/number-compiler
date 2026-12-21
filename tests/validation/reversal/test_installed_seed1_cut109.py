"""Installed exact-path baseline for the complementary seed-1 cut 109.

The literal replay supplies finite test expectations only. A future receipt
must establish admission and the width law independently.
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.sequences.double_reverse.packed_c0_aperture import (
    reverse_double_digits,
)
from tests.support.installed_wheel_fixture import installed_interpreter, module_command


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_seed1_cut109_exact_baseline(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    row: tuple[int, ...] = (1,)
    ticks = (2223, 2224, 2512, 2799, 2800)
    witnesses: dict[int, int] = {}
    for tick in range(1, max(ticks) + 1):
        row = reverse_double_digits(row)
        if tick not in ticks:
            continue
        # The complementary rail is units-first on odd physical ticks.
        # On even ticks it runs from the other end of the physical word.
        cut_digit = row[108] if tick % 2 else row[-109]
        witnesses[tick] = cut_digit
        for count in (1, 3):
            start = 108 if tick % 2 else len(row) - 108 - count
            command = module_command(
                python,
                "2rev10",
                "--seed",
                "1",
                "--nth",
                str(tick),
                "--no-value",
                "--info",
                "spatial.digit-band",
                "--spatial-band-start",
                str(start),
                "--spatial-band-count",
                str(count),
                "--format",
                "json",
            )
            if tick == 2512 and count == 1:
                refused = subprocess.run(
                    command,
                    cwd=tmp_path,
                    env=installed_environment(),
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
                assert refused.returncode == 2
                assert (
                    json.loads(refused.stderr or refused.stdout)["status"]
                    == "budget_exhausted"
                )
            command.extend(["--max-state-bits", "32768"])
            result = subprocess.run(
                command,
                cwd=tmp_path,
                env=installed_environment(),
                capture_output=True,
                text=True,
                timeout=30,
                check=True,
            )
            band = json.loads(result.stdout)["info"]["spatial.digit-band"]
            assert band["order"] == "units-first"
            assert band["digits"] == "".join(map(str, row[start : start + count]))
    assert witnesses[2224] == 1
    assert witnesses[2799] == 9
    assert witnesses[2800] == 1
    assert witnesses[2223] != witnesses[2799]
