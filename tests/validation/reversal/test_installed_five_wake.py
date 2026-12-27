"""Installed finite wake windows retain source clearance and exact fallbacks."""

import json
from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import (
    installed_interpreter,
    run_installed_console,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("enabled", (False, True))
def test_installed_five_wake_and_clearance(
    mode: Literal["native", "pure"],
    tmp_path: Path,
    enabled: bool,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    if enabled:
        monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "1")
    else:
        monkeypatch.delenv(
            "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", raising=False
        )
    python = installed_interpreter(mode)
    for clearance, ticks, count, altered, suffix in (
        (23, 24, 25, False, "111"),
        (24, 24, 25, False, "111"),
        (25, 24, 25, False, "111"),
        (25, 24, 27, False, "111"),
        (25, 24, 25, True, "111"),
        (25, 24, 25, False, "11111"),
        (513, 256, 128, False, "111"),
    ):
        source = "512966670" + "3" * clearance + suffix
        if altered:
            source = source[:20] + "4" + source[21:]
        seed = int(source[::-1])
        literal = seed
        for _ in range(ticks):
            literal = 5 * int(str(literal)[::-1])
        result = run_installed_console(
            python,
            tmp_path,
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            str(count),
            "--no-value",
            "--format",
            "json",
            timeout=30,
        )
        info = json.loads(result.stdout)["info"]
        assert info["spatial.digit-band"]["digits"] == str(literal)[::-1][:count]
        metrics = info["metrics"]["execution_metrics"]["construction"]
        work = dict(metrics["reflected_strip_work"])
        admitted = clearance >= ticks + 1 and not altered
        hit = admitted and count <= (26 if ticks == 24 else 181)
        assert work.get("wake_band_hits", 0) == int(hit)
        assert work.get("wake_admissions", 0) == int(admitted)
        native_call = enabled and mode == "native" and clearance >= ticks + 1
        assert work.get("wake_native_precheck_digits", 0) == int(
            enabled and mode == "native"
        )
        assert work.get("wake_native_calls", 0) == int(native_call)
        if native_call:
            assert work["wake_native_source_digits"] == len(str(seed))
            assert work["wake_native_decimal_digits"] == len(str(seed))
            expected_output = count if hit and len(suffix) <= 4 else 0
            assert work.get("wake_native_output_digits", 0) == expected_output
            assert work.get("wake_native_check_digits", 0) == expected_output
            assert work.get("wake_native_band_hits", 0) == int(expected_output > 0)
        if admitted:
            assert work["contact_packed_digits"] == len(str(seed))
            assert work["wake_source_digits"] == clearance + 9
        if clearance == 23:
            assert info["spatial.digit-band"]["digits"][-1] == "5"


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_initial_wake_width(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    for prefix, shrink in (("100", 0), ("310", 1)):
        seed = int(prefix + "1" * 97 + ("512966670" + "3" * 31)[::-1])
        result = run_installed_console(
            python,
            tmp_path,
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            "4",
            "--max-steps",
            "6",
            "--info",
            "arithmetic.hasse",
            "--hasse-channel",
            "shrink",
            "--no-value",
            "--format",
            "json",
            timeout=30,
        )
        packet = json.loads(result.stdout)
        info = packet["info"]["arithmetic.hasse"]
        assert packet["value"] is None
        assert info["residue_mod9"] == shrink
        assert info["physical_admission_steps"] == 0
        assert info["source_port_layers"] == 4
