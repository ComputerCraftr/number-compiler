"""Check installed source-linked Seed 196 rails and predecessor fallback."""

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
from tests.support.installed_wheel_fixture import (
    fixture_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    ("seed", "cut", "tick"),
    ((196, 151, 3005), (196, 152, 3016), (89, 151, 3006), (89, 152, 3017)),
)
def test_installed_rail_and_fallback(
    mode: Literal["native", "pure"], seed: int, cut: int, tick: int, tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    source_tick = tick - (seed == 89)
    row: tuple[int, ...] = (6, 9, 1)
    for _ in range(source_tick):
        row = reverse_double_digits(row)
    start = len(row) - cut if source_tick % 2 == 0 else cut - 1
    args = (
        "2rev10",
        "--seed",
        str(seed),
        "--nth",
        str(tick),
        "--max-state-bits",
        "32768",
        "--no-value",
        "--info",
        "spatial.digit-band",
        "--spatial-band-start",
        str(start),
        "--spatial-band-count",
        "1",
        "--format",
        "json",
    )
    fixture = Path(__file__).with_name("installed_seed196_rail_fixture.py")
    env = {**installed_environment(), "NUMBER_COMPILER_ENABLE_SEED196_RAIL": "1"}
    hit = subprocess.run(
        fixture_command(python, fixture, *args),
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    packet = json.loads(hit.stdout)["info"]["spatial.digit-band"]
    assert packet["digits"] == str(row[start])
    # The disabled route uses the regular implementation and preserves packets.
    disabled = subprocess.run(
        module_command(python, *args),
        cwd=tmp_path,
        env={**env, "NUMBER_COMPILER_ENABLE_SEED196_RAIL": "0"},
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    assert json.loads(disabled.stdout)["info"]["spatial.digit-band"] == packet
    # An adjacent position is outside the single-cut observer.
    adjacent = list(args)
    adjacent[adjacent.index("--spatial-band-start") + 1] = str(start + 2)
    refused = subprocess.run(
        fixture_command(python, fixture, *adjacent),
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert refused.returncode != 0
    assert "certified rail did not handle" in refused.stderr

    # A multi-digit demand must use the ordinary path.
    wide = list(args)
    wide[wide.index("--spatial-band-count") + 1] = "3"
    fallback = subprocess.run(
        module_command(python, *wide),
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    assert json.loads(fallback.stdout)["info"]["spatial.digit-band"][
        "digits"
    ] == "".join(map(str, row[start : start + 3]))

    # The observer cannot bypass the term's existing resource budget.
    budget = list(args)
    budget[budget.index("--max-state-bits") + 1] = "8"
    refused_budget = subprocess.run(
        module_command(python, *budget),
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert refused_budget.returncode != 0
