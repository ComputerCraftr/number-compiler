"""Exercise measurements and absent lanes through both installed entry points."""

import json
import subprocess
import sys
from pathlib import Path
from platform import machine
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
def test_installed_metrics_schema(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)

    def invoke(command: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            command,
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )

    prime_command = console_command(
        interpreter,
        "A000040",
        "--nth",
        "10001",
        "--format",
        "json",
        "--info",
        "metrics",
    )
    prime = invoke(prime_command)
    row = json.loads(prime.stdout)
    assert row["value"] == "104743"
    work = row["info"]["metrics"]
    assert work["schema_version"] == 9
    assert work["index"] == 10001 and work["index_unit"] == "oeis_index"
    assert "prime_request_allocations" not in work
    auto_native = sys.platform == "linux" and machine().lower() in {"x86_64", "amd64"}
    if mode == "pure" or not auto_native:
        assert work["prime_scheduler_work"] > 0
        assert "prime_native_work" not in work
        assert "prime_native_peak_rows" not in work
    if mode == "native":
        # The hardware-default route and an available native backend are
        # separate contracts. On other hosts, test the documented opt-in.
        if not auto_native:
            explicit = invoke(
                console_command(
                    interpreter,
                    "prime",
                    "--nth",
                    "10000",
                    "--format",
                    "json",
                    "--info",
                    "metrics",
                    "--prime-count-mode",
                    "balanced",
                )
            )
            selected = json.loads(explicit.stdout)
            assert selected["value"] == row["value"]
            work = selected["info"]["metrics"]
            assert work["schema_version"] == 9
            assert work["index"] == 10000 and work["index_unit"] == "prime_index"
            assert "prime_request_allocations" not in work
        assert work["prime_native_work"] > 0
        assert work["prime_native_peak_rows"] > 0
        assert "prime_scheduler_work" not in work

    cf = invoke(
        module_command(interpreter, "A000351", "--nth", "3", "--info", "metrics"),
    )
    assert cf.stdout == "125\n"
    direct = json.loads(cf.stderr)["metrics"]
    assert direct["schema_version"] == 9
    assert direct["source_work"]["mahler_cf_direct_row_issuances"] == 1
    assert "mahler_cf_direct_row_tile_hits" not in direct["source_work"]
    assert "construction_steps" not in direct

    boundary = invoke(
        module_command(
            interpreter,
            "A000225",
            "--nth",
            "0",
            "--info",
            "metrics",
            "--format",
            "json",
        ),
    )
    row = json.loads(boundary.stdout)
    assert row["value"] == "0"
    absent = row["info"]["metrics"]
    assert absent["schema_version"] == 9
    assert absent["execution_metrics_scope"] == "unavailable_for_this_boundary"
    assert "source_work" not in absent
