"""Exercise the issued fixed chart through both installed CLI variants."""

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.xor_rev8.literal import xor_oct_step
from tests.support.installed_wheel_fixture import console_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_fixed_chart_and_unsettled_refusal(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    index = str(2**4096 + 17)
    options = (
        "--nth",
        index,
        "--max-index-bits",
        "5000",
        "--max-state-bits",
        "128",
        "--no-value",
        "--info",
        "spatial.digit-band",
        "--info",
        "metrics",
        "--spatial-band-count",
        "16",
        "--format",
        "json",
    )
    result = subprocess.run(
        console_command(
            python, "xor2rev8", "--seed", str(int("1036303230520542", 8)), *options
        ),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(result.stdout)
    assert packet["info"]["spatial.digit-band"]["digits"] == "2457334057157474"
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"]
    )
    assert work["fixed_chart_admissions"] == 1
    assert work["fixed_chart_checked_cells"] == 128
    assert "literal_steps" not in work
    rejected = subprocess.run(
        console_command(
            python,
            "xor2rev8",
            "--seed",
            str(int("112", 8)),
            *options,
            "--max-fallback-steps",
            "0",
        ),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert rejected.returncode != 0
    assert "max-fallback-steps" in rejected.stderr


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_growing_cartier_centered_band(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    width = 257
    digits = [(i * i + 3 * i + 1) % 8 for i in range(width)]
    digits[0], digits[-1] = 5, 1
    seed = sum(d << (3 * i) for i, d in enumerate(digits))
    index = 2**4096 + 2**2017 + 12345
    start = index // 2 + 508
    command = console_command(
        installed_interpreter(mode),
        "xor2rev8",
        "--seed",
        str(seed),
        "--nth",
        str(index),
        "--no-value",
        "--max-index-bits",
        "5000",
        "--max-state-bits",
        "1024",
        "--max-fallback-steps",
        "0",
        "--info",
        "spatial.digit-band",
        "--info",
        "metrics",
        "--spatial-band-start",
        str(start),
        "--spatial-band-count",
        "9",
        "--format",
        "json",
    )
    result = subprocess.run(
        command,
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(result.stdout)
    assert packet["info"]["spatial.digit-band"]["digits"] == "405731055"
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"]
    )
    assert work["growing_cartier_admissions"] == 1
    blocks = work["growing_cartier_kernel_blocks"]
    assert 1 <= blocks <= 2
    assert work["growing_cartier_high_sections"] <= blocks * 69 * index.bit_length()
    assert not {"literal_steps", "chart_entry_steps"} & work.keys()


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("word", ("6", "7", "112", "224", "3202516"))
def test_installed_bounded_source_entry(
    mode: Literal["native", "pure"], word: str, tmp_path: Path
) -> None:
    seed = int(word, 8)
    value = seed
    for _ in range(64):
        value = xor_oct_step(value, 2)
    expected = "".join(str((value >> (3 * position)) & 7) for position in range(32))
    result = subprocess.run(
        console_command(
            installed_interpreter(mode),
            "xor2rev8",
            "--seed",
            str(seed),
            "--nth",
            "64",
            "--max-fallback-steps",
            "32",
            "--max-state-bits",
            "512",
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-count",
            "32",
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
    packet = json.loads(result.stdout)
    assert packet["info"]["spatial.digit-band"]["digits"] == expected
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"]
    )
    assert work["chart_entry_admissions"] == 1
    assert 0 < work["chart_entry_steps"] <= 32
    assert work["chart_entry_digits"] > 0
