"""Independent full-cycle checks for the paired staircase decoder."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from number_compiler.arithmetic.automata.staircase_ring import (
    admit_staircase_slice,
    bounded_ring_terminal,
    staircase_band,
)
from number_compiler.resources.ledger import ResourceLedger

pytestmark = pytest.mark.validation

H = 39_591_935
# Pairs: include both directions of nearby checkpoints, half/full-orbit
# boundaries, distant points, and arbitrarily large nonnegative inputs.
PAIRS = (
    0,
    1,
    999,
    1000,
    1001,
    1999,
    2000,
    2001,
    2999,
    3000,
    3001,
    1_323_123,
    4_317_223,
    9_876_543,
    19_795_967,
    19_795_968,
    24_113_190,
    H - 1,
    H,
    H + 1,
    2 * H - 1,
    2 * H,
    2 * H + 1,
    123456789012345678901234567890,
)
TICKS = (
    0,
    1,
    1999,
    2000,
    2001,
    3999,
    4000,
    4001,
    5999,
    6000,
    6001,
    8_634_447,
    H - 1,
    H,
    H + 1,
    2 * H - 1,
    2 * H,
    2 * H + 1,
    123456789012345678901234567891,
)


def test_checkpoint_terminal_against_independent_integer_orbit(tmp_path: Path) -> None:
    source = Path(__file__).with_name("staircase_checkpoint_oracle.cpp")
    binary = tmp_path / "staircase-checkpoint-oracle"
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
        [str(binary), *(str(pair) for pair in PAIRS)],
        capture_output=True,
        text=True,
        check=True,
        timeout=15,
    )
    reference = {
        int(index): bytes(int(digit) for digit in word)
        for index, word in (line.split() for line in result.stdout.splitlines())
    }
    assert reference[0] == bytes(range(10))
    for pair in PAIRS:
        assert bounded_ring_terminal(pair) == reference[pair % H], pair
    ledger = ResourceLedger()
    for rotation in (0, 3, 9):
        physical = tuple(range(9, -1, -1))
        motif = physical[rotation:] + physical[:rotation]
        source = admit_staircase_slice(motif * 2, 0, 20, 0, ledger)
        assert source is not None
        for pair in (1001, 4_317_223, H - 1, H + 1):
            for start in (0, 7, 19):
                ring = reference[pair % H][::-1]
                first = start - pair - 4 + rotation
                expected = tuple(ring[(first + j) % 10] for j in range(13))
                assert staircase_band(source, pair, start, 13, ledger) == expected

    from number_compiler.arithmetic.automata.staircase_ring import _checkpoint_terminal

    result = subprocess.run(
        [str(binary), "--ticks", *(str(tick) for tick in TICKS)],
        capture_output=True,
        text=True,
        check=True,
        timeout=15,
    )
    ticks_reference = {
        int(index): bytes(int(digit) for digit in word)
        for index, word in (line.split() for line in result.stdout.splitlines())
    }
    for tick in TICKS:
        assert _checkpoint_terminal(tick) == ticks_reference[tick % (2 * H)], tick
