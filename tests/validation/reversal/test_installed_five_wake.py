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
def test_installed_five_wake_and_clearance(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    for clearance, count in ((23, 25), (24, 25), (25, 25), (25, 27)):
        seed = int(("512966670" + "3" * clearance + "111")[::-1])
        literal = seed
        for _ in range(24):
            literal = 5 * int(str(literal)[::-1])
        result = run_installed_console(
            python,
            tmp_path,
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            "24",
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
        assert work.get("wake_band_hits", 0) == int(clearance == 25 and count == 25)
        assert work.get("wake_admissions", 0) == int(clearance == 25)
        if clearance == 25:
            assert work["contact_packed_digits"] == len(str(seed))
            assert work["wake_source_digits"] == 34
        if clearance == 23:
            assert info["spatial.digit-band"]["digits"][-1] == "5"
