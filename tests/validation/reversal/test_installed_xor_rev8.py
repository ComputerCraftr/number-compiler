"""Run both registered octal families through isolated wheel entry points."""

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


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_xor_rev8(mode: Literal["native", "pure"], tmp_path: Path) -> None:
    python = installed_interpreter(mode)
    commands = {"xor2rev8": ("175", "5"), "xor3rev8": ("13", "3")}
    for launch in (console_command, module_command):
        help_result = subprocess.run(
            launch(python, "--list-families"),
            env=installed_environment(),
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        for family, (exact, units) in commands.items():
            assert f"{family}: --nth N" in help_result.stdout
            plain = subprocess.run(
                launch(
                    python, family, "--seed", "1", "--nth", "4", "--output-base", "8"
                ),
                env=installed_environment(),
                cwd=tmp_path,
                capture_output=True,
                text=True,
                timeout=10,
                check=True,
            )
            assert plain.stdout.strip() == exact
            band = subprocess.run(
                launch(
                    python,
                    family,
                    "--seed",
                    "1",
                    "--nth-power10",
                    "100",
                    "--no-value",
                    "--info",
                    "spatial.digit-band",
                    "--info",
                    "metrics",
                    "--max-fallback-steps",
                    "0",
                    "--format",
                    "json",
                ),
                env=installed_environment(),
                cwd=tmp_path,
                capture_output=True,
                text=True,
                timeout=10,
                check=True,
            )
            packet = json.loads(band.stdout)
            assert packet["index"] == {"encoding": "power10", "exponent": 100}
            assert packet["value"] is None
            result = packet["info"]["spatial.digit-band"]
            assert (result["digits"], result["radix"], result["order"]) == (
                units,
                8,
                "units-first",
            )
            work = dict(
                packet["info"]["metrics"]["execution_metrics"]["construction"][
                    "xor_rev8_work"
                ]
            )
            assert (
                not {"literal_steps", "cartier_endpoints", "translation_value_builds"}
                & work.keys()
            )
        dense_query = (
            "xor3rev8",
            "--seed",
            "3",
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--spatial-band-start",
            "479",
            "--spatial-band-count",
            "2",
            "--format",
            "json",
        )
        dense = subprocess.run(
            launch(python, *dense_query, "--nth", "823"),
            env=installed_environment(),
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        assert json.loads(dense.stdout)["info"]["spatial.digit-band"]["digits"] == "50"
    fixture = Path(__file__).with_name("xor_rev8_installed_fixture.py")
    subprocess.run(
        fixture_command(python, fixture),
        env=installed_environment(),
        cwd=tmp_path,
        timeout=10,
        check=True,
    )
