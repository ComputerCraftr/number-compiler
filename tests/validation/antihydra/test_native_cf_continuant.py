"""The bounded native continuant preserves the issued row and every clip."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command

pytestmark = pytest.mark.validation


def _fixture(installed: str | None, name: str, *args: str) -> list[str]:
    if installed:
        return list(
            fixture_command(installed, Path(__file__).with_name(name + ".py"), *args)
        )
    return [sys.executable, "-m", f"tests.validation.antihydra.{name}", *args]


def test_installed_irregular_head_crosses_into_settled_suffix() -> None:
    installed = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if not installed:
        pytest.skip("requires an installed native continuant wheel")
    fixture = Path(__file__).with_name("native_cf_irregular_fixture.py")
    subprocess.run(
        (installed, "-B", "-I", str(fixture)), env=installed_environment(), check=True
    )


def test_installed_native_continuant_cylinder_and_fallback() -> None:
    installed = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if installed is None:
        pytest.importorskip("number_compiler.kernels._cf_continuant")
    else:
        assert Path(installed).is_absolute() and Path(installed).is_file()
    results: dict[str, subprocess.CompletedProcess[str]] = {}
    for label, enabled, horizon in (
        ("native", True, 4096),
        ("fallback", False, 4096),
        ("short", True, 63),
    ):
        env = installed_environment() if installed else dict(os.environ)
        env["NUMBER_COMPILER_ENABLE_CF_RECIPROCAL"] = "1"
        env.pop("NUMBER_COMPILER_ENABLE_CF_CONTINUANT", None)
        if enabled:
            env["NUMBER_COMPILER_ENABLE_CF_CONTINUANT"] = "1"
        cmd = [
            *_fixture(installed, "native_cf_trace_fixture"),
            "installed" if installed else "source",
            "antihydra",
            "--nth",
            "0",
            "--no-value",
            "--format",
            "json",
            "--info",
            "arithmetic.continued-fraction",
            "--safety-horizon",
            str(horizon),
        ]
        result = subprocess.run(
            cmd, capture_output=True, text=True, env=env, check=True
        )
        calls, banks, opens, pairs, indexed, fused = map(
            int, result.stderr.strip().split("NATIVE_C_CALLS ")[-1].split()
        )
        assert (calls > 0) == (label == "native")
        assert banks + indexed == int(label == "native")
        assert pairs == (4 if label == "native" and fused else 0)
        assert indexed == int(label == "native" and fused)
        if label == "native":
            assert opens == 1 - indexed
        value = json.loads(result.stdout)["info"]["arithmetic.continued-fraction"]
        assert value["status"] == "available"
        count = value["coefficient_count"]
        if horizon == 4096:
            assert count == 540
        digits = "".join(str(5**power) for power in range(1, 60))[:count]
        entries = (1, 0, 0, 1)
        for digit in digits:
            a, b, c, d = entries
            coefficient = int(digit) + 1
            entries = (
                a * coefficient + b,
                a,
                c * coefficient + d,
                c,
            )
        assert value["matrix"] == [list(entries[:2]), list(entries[2:])]
        results[label] = result
    assert results["native"].stdout == results["fallback"].stdout


def test_native_word_alphabet_and_leading_zero_clips() -> None:
    installed = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if installed is None:
        pytest.importorskip("number_compiler.kernels._cf_continuant")
    subprocess.run(
        _fixture(installed, "native_cf_words_fixture"),
        env=installed_environment() if installed else None,
        check=True,
    )


def test_native_settled_pairs_phases_carries_and_indexed_clips() -> None:
    installed = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if installed is None:
        pytest.importorskip("number_compiler.kernels._cf_continuant")
    result = subprocess.run(
        _fixture(installed, "native_cf_pairs_fixture"),
        env=installed_environment() if installed else None,
        check=False,
    )
    if result.returncode == 77:
        pytest.skip(
            "paired emitter requires native unsigned 128-bit arithmetic and CPython 3.13+"
        )
    assert result.returncode == 0


@pytest.mark.parametrize("cap,status", [(539, "unknown"), (540, "available")])
def test_installed_paired_cylinder_cap(cap: int, status: str) -> None:
    installed = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if installed is None:
        pytest.importorskip("number_compiler.kernels._cf_continuant")
    args = [
        installed or sys.executable,
        *(["-B", "-I"] if installed else []),
        "-m",
        "number_compiler",
        "antihydra",
        "--nth",
        "0",
        "--no-value",
        "--format",
        "json",
        "--info",
        "arithmetic.continued-fraction",
        "--safety-horizon",
        "4096",
        "--continued-fraction-max-coefficients",
        str(cap),
    ]
    env = dict(
        installed_environment() if installed else os.environ,
        NUMBER_COMPILER_ENABLE_CF_RECIPROCAL="1",
    )
    results = [
        subprocess.run(
            args,
            env=dict(env, NUMBER_COMPILER_ENABLE_CF_CONTINUANT=flag),
            check=False,
            capture_output=True,
        )
        for flag in ("0", "1")
    ]
    assert all(result.returncode == (3 if cap == 539 else 0) for result in results)
    assert results[0].stdout == results[1].stdout
    packet = json.loads(results[0].stdout)["info"]["arithmetic.continued-fraction"]
    assert (packet["status"], packet["coefficient_count"]) == (status, cap)
