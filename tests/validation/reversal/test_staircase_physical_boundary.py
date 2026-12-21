"""A locally periodic staircase must not authorize a physical seam."""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

from number_compiler import DoubleReverseTermQuery, NumberCompiler
from number_compiler.arithmetic.automata.staircase_ring import (
    StaircaseSource,
    admit_staircase_slice,
    staircase_band,
)
from number_compiler.resources.ledger import ResourceLedger

pytestmark = pytest.mark.validation


def test_seed1_nine_digit_staircase_does_not_authorize_physical_source(
    tmp_path: Path,
) -> None:
    source = Path(__file__).with_name("staircase_physical_oracle.cpp")
    binary = tmp_path / "staircase-physical-oracle"
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(source),
            "-o",
            str(binary),
        ],
        check=True,
        timeout=15,
    )
    result = subprocess.run(
        [str(binary)], capture_output=True, text=True, check=True, timeout=15
    )
    row, literal = result.stdout.splitlines()
    assert len(row) == 9136 and literal == "4"
    assert row[4179:4188] == "765432109"
    assert row[4188] != "8"
    digits = bytes(int(digit) for digit in row)
    ledger = ResourceLedger()
    # Neither the nine-digit partial motif nor its actual next digit is a
    # certified cyclic source. A fictitious extension predicts the wrong digit.
    assert admit_staircase_slice(digits, 4179, 4188, 0, ledger) is None
    assert admit_staircase_slice(digits, 4179, 4189, 0, ledger) is None
    assert staircase_band(StaircaseSource(0, 7), 11, 4194, 1, ledger) == (5,)

    old_limit = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(0)
        seed = int(row[::-1])
        compiler = NumberCompiler(shared_cache=False)
        try:
            issued = compiler.project(
                DoubleReverseTermQuery(
                    22, seed=seed, max_steps=100_000, max_state_bits=100_000
                )
            )
            assert issued.read_digit_band(4189, 1) == (4,)
            metrics = issued.execution_metrics()
            assert metrics is not None
            work = dict(metrics.construction.reflected_strip_work or ())
            assert work.get("staircase_band_hits", 0) == 0
            assert work.get("staircase_checkpoint_hits", 0) == 0
        finally:
            compiler.clear_powered_cache()
    finally:
        sys.set_int_max_str_digits(old_limit)
