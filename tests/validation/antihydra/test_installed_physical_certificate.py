"""Validate the proof-bound finite physical result in an installed wheel."""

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


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_physical_certificate(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    fixture = Path(__file__).with_name("antihydra_physical_installed_fixture.py")
    completed = subprocess.run(
        fixture_command(installed_interpreter(mode), fixture),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=20,
    )
    result = json.loads(completed.stdout)
    assert (result["index"], result["value"], result["head"], result["ticks"]) == (
        3,
        27,
        17,
        419,
    )
    assert result["proof_theorem"] == (
        "Antihydra_Physical_Release.antihydra_blank_physical_three"
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_physical_certificate_cli(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    from importlib.resources import files

    from number_compiler.sequences.antihydra.physical_certificate import (
        PHYSICAL_RESULT_ASSET,
    )

    python = installed_interpreter(mode)
    certificate = tmp_path / "receipt.json"
    payload = files("number_compiler").joinpath(PHYSICAL_RESULT_ASSET).read_bytes()
    certificate.write_bytes(payload)
    environment = installed_environment()
    args = ("--no-value", "--info", "safety.certificate", "--format", "json")
    supplied = ("--physical-certificate", str(certificate))
    for entry in (console_command, module_command):
        completed = subprocess.run(
            entry(python, "antihydra", "--nth", "3", *args, *supplied),
            cwd=tmp_path,
            env=environment,
            capture_output=True,
            text=True,
            check=True,
            timeout=15,
        )
        packet = json.loads(completed.stdout)
        observation = packet["info"]["safety.certificate"]
        assert packet["value"] is None and observation["physical_result_verified"]
        assert observation["certificate"]["ticks"] == 419

    packaged = subprocess.run(
        module_command(python, "antihydra", "--nth", "3", *args),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        check=True,
        timeout=15,
    )
    assert json.loads(packaged.stdout) == packet

    refused = subprocess.run(
        module_command(python, "antihydra", "--nth", "4", *args),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        timeout=15,
    )
    assert refused.returncode == 3
    packet = json.loads(refused.stdout)["info"]["safety.certificate"]
    assert packet["status"] == "unknown" and "certificate" not in packet

    certificate.write_bytes(payload.replace(b'"head":17', b'"head":18'))
    rejected = subprocess.run(
        console_command(python, "antihydra", "--nth", "3", *args, *supplied),
        cwd=tmp_path,
        env=environment,
        capture_output=True,
        text=True,
        timeout=15,
    )
    assert rejected.returncode == 2 and not rejected.stdout
