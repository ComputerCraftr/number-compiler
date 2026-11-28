"""Installed automatic 2rev10 root dispatch and exact opt-out controls."""

from __future__ import annotations

import hashlib
import json
import os
import platform
import subprocess
from pathlib import Path
from typing import Any, cast

import pytest

pytestmark = pytest.mark.validation


def _run(
    seed: int, ticks: int, bits: int, enabled: bool, *, pure: bool = False
) -> tuple[int, dict[str, Any] | str]:
    key = (
        "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"
        if pure
        else "NUMBER_COMPILER_INSTALLED_PYTHON"
    )
    python = os.environ.get(key)
    if python is None or (
        not pure and os.environ.get("NUMBER_COMPILER_TEST_NATIVE_ROOT") != "1"
    ):
        pytest.skip("set the appropriate installed wheel interpreter")
    if not pure and platform.machine().lower() not in {"arm64", "aarch64"}:
        pytest.skip("automatic extended root dispatch is admitted on ARM64")
    env = os.environ.copy()
    env.pop("PYTHONPATH", None)
    env.pop("PYTHONHOME", None)
    if enabled:
        env.pop("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", None)
    else:
        env["NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY"] = "0"
    process = subprocess.run(
        [
            str(Path(python).with_name("number-compiler")),
            "2rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--max-steps",
            str(ticks),
            "--max-state-bits",
            str(bits),
            "--max-output-bits",
            str(bits),
            "--info",
            "metrics",
            "--format",
            "json",
        ],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
        env=env,
    )
    packet = (
        cast(dict[str, Any], json.loads(process.stdout))
        if process.stdout
        else process.stderr
    )
    return process.returncode, packet


@pytest.mark.parametrize(
    ("seed", "ticks", "bits", "digest"),
    (
        (
            73,
            4096,
            8192,
            "27469963fad20945c64c7a89b4fdf1a485039e5e8cfe441b15cc4ddaf835e8ce",
        ),
        (
            196,
            4096,
            8192,
            "99fc540f0be06f693927c2c49dce12dfff6d5cf948905bd258afd59bbdc6d86c",
        ),
        (
            73,
            16384,
            65536,
            "3e7547fe009396cbf83264684ccacca62f093bdab58d13d30c1f5543bc904420",
        ),
        (
            196,
            16384,
            65536,
            "8fb65ee421b7e10a18decf186fae2fef9f00d1e3b8c96130c4df27b99052f85b",
        ),
    ),
)
def test_installed_root_dispatch_and_optout(
    seed: int, ticks: int, bits: int, digest: str
) -> None:
    auto_code, automatic = _run(seed, ticks, bits, True)
    old_code, fallback = _run(seed, ticks, bits, False)
    assert auto_code == old_code == 0
    assert isinstance(automatic, dict) and isinstance(fallback, dict)
    assert automatic["value"] == fallback["value"]
    assert hashlib.sha256(automatic["value"].encode()).hexdigest() == digest
    work = automatic["info"]["metrics"]["execution_metrics"]["construction"]
    assert work["composite_applications"] == 1
    assert dict(work["packed_diagonal_work"])["row_evaluations"] == 0
    fallback_work = fallback["info"]["metrics"]["execution_metrics"]["construction"]
    assert dict(fallback_work["packed_diagonal_work"])["row_evaluations"] > 0


def test_installed_root_keeps_state_bit_refusal() -> None:
    code, packet = _run(196, 4096, 4096, True)
    assert code == 2
    assert isinstance(packet, str) and "state-bit budget" in packet


def test_installed_pure_wheel_keeps_exact_fallback() -> None:
    code, packet = _run(196, 4096, 8192, True, pure=True)
    assert code == 0 and isinstance(packet, dict)
    assert hashlib.sha256(packet["value"].encode()).hexdigest() == (
        "99fc540f0be06f693927c2c49dce12dfff6d5cf948905bd258afd59bbdc6d86c"
    )
    work = packet["info"]["metrics"]["execution_metrics"]["construction"]
    assert dict(work["packed_diagonal_work"])["row_evaluations"] > 0
