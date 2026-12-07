"""Installed CLI zero-output width contraction controls."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command, installed_interpreter

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_zero_width_contraction(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    seed = int("6512" * 256, 8)
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL"] = "1"
    result = subprocess.run(
        console_command(
            installed_interpreter(mode),
            "xor3rev8",
            "--seed",
            str(seed),
            "--nth",
            "1",
            "--no-value",
            "--info",
            "spatial.hermite",
            "--info",
            "metrics",
            "--spatial-band-count",
            "5",
            "--format",
            "json",
        ),
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    info = json.loads(result.stdout)["info"]
    assert info["spatial.hermite"]["coefficients"] == [0, 0]
    work = dict(info["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"])
    assert work["width_zero_hits"] == 1
    assert work["width_relation_nodes"] > 0
    assert "spatial_leaf_actions" not in work


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    ("family", "motif"), (("xor2rev8", "52"), ("xor3rev8", "6512"))
)
def test_installed_zero_successor_reuses_physical_action(
    mode: Literal["native", "pure"], family: str, motif: str, tmp_path: Path
) -> None:
    seed = int(motif * 256, 8)
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL"] = "1"
    result = subprocess.run(
        console_command(
            installed_interpreter(mode),
            family,
            "--seed",
            str(seed),
            "--nth",
            "8",
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-count",
            "5",
            "--format",
            "json",
        ),
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    info = json.loads(result.stdout)["info"]
    assert info["spatial.digit-band"]["digits"] == "00000"
    work = dict(info["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"])
    if family == "xor3rev8":
        assert work["width_zero_hits"] == 1
    assert work["spatial_physical_action_hits"] >= 6
    assert work["spatial_paired_columns"] < len(motif * 256)


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_hidden_mutation_uses_exact_fallback(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    word = "6512" * 128 + "6412" + "6512" * 127
    seed = int(word, 8)
    value = seed ^ (3 * int(word[::-1], 8))
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL"] = "1"
    result = subprocess.run(
        console_command(
            installed_interpreter(mode),
            "xor3rev8",
            "--seed",
            str(seed),
            "--nth",
            "1",
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-count",
            "12",
            "--format",
            "json",
        ),
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    info = json.loads(result.stdout)["info"]
    assert info["spatial.digit-band"]["digits"] == format(value, "o")[::-1][:12]
    work = dict(info["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"])
    assert "width_zero_hits" not in work
