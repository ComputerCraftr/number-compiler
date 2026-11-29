"""Installed sparse carry route, exact packet, and phase work."""

import json
import os
import subprocess
from pathlib import Path
from typing import cast

import pytest

from tests.support.report_values import pop_observation_counters


@pytest.mark.validation
@pytest.mark.parametrize(
    ("horizon", "beyond_word"), ((4064, False), (64, False), (4064, True))
)
def test_installed_sparse_carry_routes(horizon: int, beyond_word: bool) -> None:
    native = os.environ.get("NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON")
    pure = os.environ.get("NUMBER_COMPILER_INSTALLED_PURE_PYTHON")
    if native is None or pure is None:
        pytest.skip("requires fresh native Collatz and pure wheels")
    valuation = 4032 if beyond_word else 4064
    source = (2064683 << valuation) - 1
    offsets = (1, 2, 4, 11, 13, 16, 32) if beyond_word else (1, 2, 4, 11, 13, 16)
    cuts = ",".join(str(valuation + offset) for offset in offsets)
    environment = os.environ.copy()
    environment.pop("PYTHONPATH", None)
    environment.pop("NUMBER_COMPILER_ENABLE_COLLATZ_CARRY", None)
    packets: list[dict[str, object]] = []
    work: list[dict[str, int]] = []
    for python in (native, pure):
        result = subprocess.run(
            [
                str(Path(python).with_name("number-compiler")),
                "collatz",
                "--seed",
                str(source),
                "--nth",
                "0",
                "--no-value",
                "--info",
                "temporal.carry-bellman",
                "--info",
                "metrics",
                "--temporal-bellman-cuts",
                cuts,
                "--temporal-bellman-horizon",
                str(min(horizon, valuation)),
                "--format",
                "json",
            ],
            env=environment,
            capture_output=True,
            text=True,
            timeout=15,
            check=True,
        )
        packet: dict[str, object] = json.loads(result.stdout)
        observations = pop_observation_counters(packet)
        work.append(
            dict(
                cast(
                    list[tuple[str, int]] | None,
                    observations["collatz_sparse_carry_work"],
                )
                or ()
            )
        )
        packets.append(packet)
    assert packets[0] == packets[1]
    admitted = horizon == 4064 and not beyond_word
    if admitted:
        assert work == [
            {"native_calls": 1, "native_phases": 2032},
            {"python_phases": 2032},
        ]
        observation = cast(dict[str, dict[str, object]], packets[0]["info"])[
            "temporal.carry-bellman"
        ]
        assert observation["first_normalized_offset"] == 4064
        assert (
            cast(dict[str, object], observation["corrected"])["first_normalized_offset"]
            is None
        )
    else:
        assert work == [{}, {}]
