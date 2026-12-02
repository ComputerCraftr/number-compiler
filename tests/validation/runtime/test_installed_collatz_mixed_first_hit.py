"""The installed OEIS route counts source-certified mixed physical steps."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_mixed_first_hit_and_changed_source(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    source = (1 << 160) + 48_233_076_155_686_138_603
    interpreter = installed_interpreter(mode)
    for launch, seed, expected, admitted in (
        (console_command, source, 1494, True),
        (module_command, source << 53, 1547, True),
        (module_command, source + (1 << 16), 1021, False),
    ):
        literal, ticks = seed, 0
        while literal != 1:
            literal = 3 * literal + 1 if literal & 1 else literal // 2
            ticks += 1
        result = subprocess.run(
            launch(
                interpreter,
                "a006577",
                "--nth",
                str(seed),
                "--info",
                "metrics",
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        packet = json.loads(result.stdout)
        work = packet["info"]["metrics"]["source_work"]
        assert packet["value"] == str(ticks) == str(expected)
        assert work["collatz_first_hit_physical_ticks"] == ticks
        assert bool(work.get("collatz_mixed_clock_admitted_macros", 0)) == admitted
        if not admitted:
            assert work.get("collatz_mixed_clock_cylinder_checks", 0) == 0
