"""Installed odd cut-415 reads agree with independent physical rows."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)
from tests.validation.reversal.test_reflected_boundary_closure import literal_snapshots

pytestmark = pytest.mark.validation


def _width(tick: int) -> int:
    """Use the checked tick-nine width and the physical 0,0,1,1 growth word."""
    cycles, remainder = divmod(tick - 9, 4)
    return 5 + 2 * cycles + sum((0, 0, 1, 1)[:remainder])


@pytest.fixture(scope="module")
def cases() -> list[dict[str, int | str]]:
    huge = 10**100 + 1
    ticks = (9967, 10543, 11119, 11695, 9969, 9971, 9973, huge)
    # The checked source-conditioned joined return has period 1728.  Only
    # the demanded huge phase is reduced; no phase table is constructed.
    references = {
        tick: 9967 + (tick - 9967) % 1728 if tick == huge else tick for tick in ticks
    }
    rows = literal_snapshots(1, set(references.values()))
    output: list[dict[str, int | str]] = []
    for tick in ticks:
        reference = references[tick]
        row = rows[reference]
        assert len(row) == _width(reference)
        output.extend(
            (
                {
                    "tick": tick,
                    "start": 413,
                    "count": 3,
                    "digits": row[-416:-413][::-1],
                },
                {
                    "tick": tick,
                    "start": _width(tick) - 415,
                    "count": 2,
                    "digits": row[413:415][::-1],
                },
            )
        )
    return output


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_odd_cut415_avoids_endpoint_and_old_closure(
    mode: Literal["native", "pure"], cases: list[dict[str, int | str]], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    result = subprocess.run(
        fixture_command(
            python,
            Path(__file__).with_name("cut415_odd_installed_fixture.py"),
            json.dumps(cases),
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=50,
        check=True,
    )
    assert json.loads(result.stdout)["cases"] == len(cases)


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("entry", ("console", "module"))
def test_installed_cut415_user_entry_points(
    mode: Literal["native", "pure"],
    entry: Literal["console", "module"],
    cases: list[dict[str, int | str]],
    tmp_path: Path,
) -> None:
    python = installed_interpreter(mode)
    command_for = console_command if entry == "console" else module_command
    for case in (cases[0], cases[1], cases[-2], cases[-1]):
        command = command_for(
            python,
            "2rev10",
            "--seed",
            "1",
            "--nth",
            str(case["tick"]),
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--spatial-band-start",
            str(case["start"]),
            "--spatial-band-count",
            str(case["count"]),
            "--format",
            "json",
        )
        result = subprocess.run(
            command,
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
            check=True,
        )
        packet = json.loads(result.stdout)
        band = packet["info"]["spatial.digit-band"]
        assert packet["value"] is None and band["digits"] == case["digits"]
        assert (band["start"], band["count"], band["order"]) == (
            case["start"],
            case["count"],
            "units-first",
        )
