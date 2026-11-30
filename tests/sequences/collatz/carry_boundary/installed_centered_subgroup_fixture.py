"""Exercise the installed Collatz carry consumer without checkout imports."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from importlib.metadata import distribution
from pathlib import Path

import number_compiler
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.collatz.carry_boundary.future_carry_bellman import (
    centered_carry_signal,
)


def check_high_cut() -> None:
    valuation = 10_000
    cuts = tuple(range(valuation + 1, valuation + 14))
    ledger = ResourceLedger()
    for horizon, expected in ((4095, None), (4096, 4096), (8192, 4096)):
        signal = centered_carry_signal(
            (1 << valuation) - 1,
            cuts,
            horizon=horizon,
            max_phase_states=1,
            ledger=ledger,
        )
        assert (signal.hits.homogeneous, signal.hits.corrected) == (expected, None)
        assert ledger.nodes == ledger.entries == 0


def main_check() -> None:
    dist = distribution("number-compiler")
    assert dist.files is not None and number_compiler.__file__ is not None
    owned = {Path(str(dist.locate_file(path))).resolve() for path in dist.files}
    assert Path(number_compiler.__file__).resolve() in owned
    check_high_cut()
    env = os.environ.copy()
    env.pop("PYTHONPATH", None)
    env.pop("PYTHONHOME", None)
    command = Path(sys.executable).with_name("number-compiler")
    result = subprocess.run(
        [
            str(command),
            "collatz",
            "--seed",
            "31",
            "--nth",
            "0",
            "--no-value",
            "--info",
            "temporal.carry-bellman",
            "--temporal-bellman-cuts",
            "6,7,8",
            "--temporal-bellman-horizon",
            "4",
            "--format",
            "json",
        ],
        capture_output=True,
        check=True,
        text=True,
        timeout=30,
        env=env,
    )
    packet = json.loads(result.stdout)["info"]["temporal.carry-bellman"]
    assert packet["first_normalized_offset"] == 4
    assert packet["first_physical_offset"] == 8
    assert packet["corrected"]["first_normalized_offset"] is None
    print("installed high-cut cap-one and CLI carry actions exact")


if __name__ == "__main__":
    main_check()
