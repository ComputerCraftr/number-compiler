"""Installed sparse carry route, exact packet, and phase work."""

import json
import os
import subprocess
from typing import cast

import pytest

from devtools.checks.host_platform import HostPlatform, host_platform
from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command
from tests.support.report_values import pop_observation_counters


@pytest.mark.validation
@pytest.mark.parametrize(
    ("horizon", "last_cut"), ((4064, 16), (64, 16), (4032, 32), (4032, 63), (4031, 64))
)
def test_installed_sparse_carry_routes(horizon: int, last_cut: int) -> None:
    native = os.environ.get("NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON")
    pure = os.environ.get("NUMBER_COMPILER_INSTALLED_PURE_PYTHON")
    if native is None or pure is None:
        pytest.skip("requires fresh native Collatz and pure wheels")
    valuation = horizon if last_cut > 16 else 4064
    source = (2064683 << valuation) - 1
    offsets = sorted({1, 2, 4, 11, 13, 16, last_cut})
    cuts = ",".join(str(valuation + offset) for offset in offsets)
    environment = installed_environment()
    environment.pop("NUMBER_COMPILER_ENABLE_COLLATZ_CARRY", None)
    packets: list[dict[str, object]] = []
    work: list[dict[str, int]] = []
    for python in (native, pure):
        result = subprocess.run(
            console_command(
                python,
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
                str(horizon),
                "--format",
                "json",
            ),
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
                    observations.get("collatz_sparse_carry_work"),
                )
                or ()
            )
        )
        packets.append(packet)
    assert packets[0] == packets[1]
    if horizon == 4064:
        python_work = {"python_phases": 2032}
        native_work = (
            {"native_calls": 1, "native_phases": 2032}
            if host_platform() == HostPlatform("macos", "arm64")
            else python_work
        )
        assert work == [native_work, python_work]
        observation = cast(dict[str, dict[str, object]], packets[0]["info"])[
            "temporal.carry-bellman"
        ]
        assert observation["first_normalized_offset"] == 4064
        assert (
            cast(dict[str, object], observation["corrected"])["first_normalized_offset"]
            is None
        )
    elif horizon >= 128 and last_cut < 64:
        assert work[0] == work[1]
        assert 1 <= work[0]["python_phases"] <= horizon // 2
        assert set(work[0]) == {"python_phases"}
    else:
        assert work == [{}, {}]
