"""Check the wheel's distinct ordered, polynomial and support outputs."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    assert_budget_refusal,
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_cf_coefficients(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    cases: list[tuple[list[str], str, object]] = [
        (
            ["--continued-fraction-complete-rows", "256", "--modulus", "5"],
            "matrix",
            [3, 4, 1, 0],
        ),
        (["--continued-fraction-exact-count", "9,9,5,0,1,31,32,3"], "count", 27),
        (
            ["--continued-fraction-complete-rows", "1024", "--modulus", "5"],
            "matrix",
            [1, 1, 3, 2],
        ),
        (["--continued-fraction-defect", "9,9,5,0,1,31,32,3"], "parity", 1),
        (
            [
                "--continued-fraction-temporal-band",
                "2,2,2,100000001",
                "--continued-fraction-covector=-1,-6,2",
                "--modulus",
                "625",
                "--max-observer-terms",
                "0",
            ],
            "coefficients",
            [624, 619, 2],
        ),
        (
            [
                "--continued-fraction-polynomial=-1,0,0,225",
                "--continued-fraction-max-coefficients",
                "2",
            ],
            "decision",
            "excluded",
        ),
        (
            [
                "--continued-fraction-complete-rows",
                "2",
                "--modulus",
                "5",
                "--continued-fraction-covector=0,-1,0,0,0,1,0",
            ],
            "coefficients",
            [0, 1, 0, 0, 0, 4, 0],
        ),
    ]
    for i, (args, key, expected) in enumerate(cases):
        entry = console_command if i % 2 else module_command
        call = subprocess.run(
            entry(
                python,
                "antihydra",
                "--nth",
                "0",
                "--no-value",
                "--info",
                "arithmetic.continued-fraction",
                "--format",
                "json",
                *args,
            ),
            cwd=tmp_path,
            env=installed_environment(),
            text=True,
            capture_output=True,
            check=True,
            timeout=15,
        )
        packet = json.loads(call.stdout)["info"]["arithmetic.continued-fraction"]
        assert packet[key] == expected
        if key == "matrix":
            assert packet["terminal_dispatches"] == 0
            assert packet["work"]["tile_hits"] > 0
            assert packet["work"]["coefficient_work"] < packet["coefficient_count"]
            assert packet["work"]["native"] is (mode == "native")
        if key == "parity":
            assert "count" not in packet


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_forward_cf_full_action(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    subprocess.run(
        fixture_command(
            installed_interpreter(mode),
            Path(__file__).with_name("forward_cf_full_action_fixture.py"),
        ),
        cwd=tmp_path,
        env=installed_environment(),
        text=True,
        capture_output=True,
        check=True,
        timeout=30,
    )


@pytest.mark.validation
def test_installed_cf_streamed_budget(tmp_path: Path) -> None:
    """Exercise native stream geometry on supported CPUs and a portable face elsewhere."""
    from devtools.checks.host_platform import host_platform

    python = installed_interpreter("native")
    host = host_platform()
    cases = [(9, 5, 31, 32, 3, 27)]
    if host.machine == "arm64" or (
        host.system == "linux"
        and host.machine == "x86_64"
        and "avx2" in Path("/proc/cpuinfo").read_text(encoding="ascii").split()
    ):
        cases.append((22, 20, 65535, 0, 0, 54647))
        if host.machine == "x86_64":
            cases.append((26, 24, 1048575, 0, 0, 873831))
    for cut, width, mask, fixed, sector, expected in cases:
        args = console_command(
            python,
            "antihydra",
            "--nth",
            "0",
            "--no-value",
            "--info",
            "arithmetic.continued-fraction",
            "--continued-fraction-exact-count",
            f"{cut},{cut},{width},0,1,{mask},{fixed},{sector}",
            "--format",
            "json",
        )
        result = subprocess.run(
            args,
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            check=True,
            timeout=15,
        )
        packet = json.loads(result.stdout)["info"]["arithmetic.continued-fraction"]
        assert packet["count"] == expected
        work = packet["work"]
        assert work["coefficient_work"] <= 1_000_000
        if cut >= 22:
            assert work["native"] and work["separator_lanes"] == mask + 1
            assert work["peak_modes"] <= cut
        refused = subprocess.run(
            [*args, "--max-observer-terms", str(work["coefficient_work"] - 1)],
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=15,
        )
        assert_budget_refusal(refused, "budget exceeded")
