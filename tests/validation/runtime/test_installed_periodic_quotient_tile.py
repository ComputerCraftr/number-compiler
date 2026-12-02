"""Differential checks for the optional binary predecessor word-RAM leaf."""

from __future__ import annotations

import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import installed_interpreter

_CHECK = """
import sys
from random import Random
from number_compiler.kernels import periodic_quotient_tile_kernel

kernel = periodic_quotient_tile_kernel()
if sys.argv[1] == 'pure':
    assert kernel is None
    raise SystemExit(0)
if kernel is None:
    raise SystemExit(5)

rng = Random(322)
for period in (7, 21):
    for _ in range(150):
        cuts = (0, *sorted(rng.sample(range(1, 64), rng.randrange(3))), 64)
        segments = tuple(
            (rng.randrange(1 << period), rng.randrange(period), end - start)
            for start, end in zip(cuts, cuts[1:])
        )
        expected = sum(
            ((motif >> ((phase + bit) % period)) & 1) << (cuts[i] + bit)
            for i, (motif, phase, length) in enumerate(segments)
            for bit in range(length)
        )
        assert kernel(period, segments) == expected

assert kernel(7, ((127, 6, 64),)) == (1 << 64) - 1
for period, segments in (
    (3, ((1, 0, 1),)),
    (7, ()),
    (7, ((True, 0, 1),)),
    (7, ((128, 0, 1),)),
    (7, ((1, 7, 1),)),
    (21, ((1, 0, 64), (1, 0, 1))),
):
    try:
        kernel(period, segments)
    except (TypeError, ValueError):
        continue
    raise AssertionError('the native leaf accepted a malformed packed band')
"""


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_periodic_wordram_abi(
    mode: Literal["pure", "native"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT"] = "1"
    completed = subprocess.run(
        [interpreter, "-I", "-c", _CHECK, mode],
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        timeout=15,
    )
    if mode == "native" and completed.returncode == 5:
        pytest.skip("wheel was built without the optional periodic quotient tile")
    assert completed.returncode == 0, completed.stderr
