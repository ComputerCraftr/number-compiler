"""Observe the installed pointed CLI action and its exact fringe route."""

import json
import os
import subprocess
from pathlib import Path

import pytest

from tests.support.reverse_add_source_data import iterate_double_reverse


@pytest.mark.validation
@pytest.mark.parametrize(
    ("ticks", "position", "bits", "receives", "reads", "cones"),
    [(4, 4, 4096, 1, 5, 0), (4, 0, 4096, 0, 0, 1), (4, 4, 19, 0, 0, 0)],
)
def test_installed_receiving_route(
    ticks: int, position: int, bits: int, receives: int, reads: int, cones: int
) -> None:
    installed = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if installed is None:
        pytest.skip("requires an installed number-compiler wheel")
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    seed = 173488
    command = [
        installed,
        "-I",
        str(fixture),
        "pointed",
        "2rev10",
        "--seed",
        str(seed),
        "--nth",
        str(ticks),
        "--max-state-bits",
        str(bits),
        "--no-value",
        "--info",
        "spatial.stencil",
        "--spatial-stencil-position",
        str(position),
        "--format",
        "json",
    ]
    result = subprocess.run(command, capture_output=True, text=True, timeout=30)
    _, marker, profile = result.stderr.rpartition("POINTED_WORK ")
    assert marker, result.stderr
    assert json.loads(profile) == {
        "receiving_actions": receives,
        "selected_source_reads": reads,
        "cone_calls": cones,
    }
    if bits == 19:
        assert result.returncode == 2 and "budget" in result.stderr
        return
    assert result.returncode == 0, result.stderr
    value = iterate_double_reverse(seed, ticks)
    packet = json.loads(result.stdout)
    stencil = packet["info"]["spatial.stencil"]
    assert packet["value"] is None and stencil["position"] == position
    assert stencil["digit"] == int(str(value)[-position - 1])
    assert stencil["width"] == len(str(value))
    assert stencil["paired_steps"] == 2 and stencil["prefix_steps"] == 0
