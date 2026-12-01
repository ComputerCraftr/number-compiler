"""Compare installed Fermat transfer packets with independent integer arithmetic."""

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
    run_installed_wheel_fixture,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_negacyclic_packet_matches_literal_arithmetic(
    mode: Literal["pure", "native"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    cases = ((0, 1), (1, 4), (2, 11), (8, 4096))
    for command in (console_command, module_command):
        for index, steps in cases:
            result = subprocess.run(
                command(
                    python,
                    "fermat",
                    "--nth",
                    str(index),
                    "--no-value",
                    "--info",
                    "temporal.matrix",
                    "--temporal-matrix-kind",
                    "negacyclic",
                    "--temporal-matrix-steps",
                    str(steps),
                    "--format",
                    "json",
                ),
                cwd=tmp_path,
                env=installed_environment(),
                capture_output=True,
                text=True,
                check=True,
                timeout=30,
            )
            report = json.loads(result.stdout)
            packet = report["info"]["temporal.matrix"]
            width = 1 << index
            modulus = (1 << width) + 1
            level = width - 1
            source = pow(3, 1 << level, modulus)
            exact_product = source * 3**steps
            high, low = divmod(3 * source, 1 << width)
            assert report["value"] is None
            assert packet["matrix_report_version"] == 3
            assert packet["source_level"] == level
            assert packet["physical_steps"] == steps
            assert packet["width_bits"] == width
            assert packet["modulus"] == modulus
            assert packet["source_residue"] == source
            assert packet["endpoint_residue"] == exact_product % modulus
            assert packet["canonical_source_wrap_bits"] == 32
            assert packet["canonical_source_wrap"] == (exact_product // modulus) % (
                1 << 32
            )
            assert (
                packet["canonical_inlet_low"],
                packet["canonical_inlet_high_correction"],
            ) == (low, -high)
            assert packet["primality_authority"] is False
            assert packet["execution_authority"] is False
            if (index, steps) == (1, 4):
                assert packet["endpoint_residue"] == 1 << width


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_negacyclic_guards_reject_out_of_bounds(
    mode: Literal["pure", "native"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    for index, steps in ((9, 1), (2, 4097)):
        result = subprocess.run(
            module_command(
                python,
                "fermat",
                "--nth",
                str(index),
                "--no-value",
                "--info",
                "temporal.matrix",
                "--temporal-matrix-kind",
                "negacyclic",
                "--temporal-matrix-steps",
                str(steps),
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert result.returncode == 2
        assert result.stderr


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_negacyclic_source_avoids_replay(
    mode: Literal["pure", "native"],
) -> None:
    fixture = Path(__file__).with_name("fermat_tripling_installed_fixture.py")
    run_installed_wheel_fixture(fixture, mode)
