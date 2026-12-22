"""Independent full-cycle checks for the paired staircase decoder."""

from __future__ import annotations

import os
import subprocess
from io import BytesIO
from pathlib import Path
from random import Random
from unittest.mock import Mock

import pytest

from number_compiler.arithmetic.automata.staircase_ring import (
    admit_staircase_slice,
    bounded_ring_terminal,
    staircase_band,
)
from number_compiler.resources.ledger import ResourceLedger

pytestmark = pytest.mark.validation

H = 39_591_935
SIGNED_PAIRS = (
    -33,
    -64,
    -65,
    -66,
    -1999,
    -2001,
    -H,
    -H - 1,
    -2 * H + 1,
    -123456789012345678901234567890,
)
# Pairs: include both directions of nearby checkpoints, half/full-orbit
# boundaries, distant points, and arbitrarily large nonnegative inputs.
PAIRS = (
    (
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
    + tuple(Random(20261221 + i).randrange(2 * H) for i in range(12))
    + tuple(p % H for p in SIGNED_PAIRS)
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
) + tuple(Random(20261321 + i).randrange(2 * H) for i in range(12))


def test_checkpoint_terminal_against_independent_integer_orbit(tmp_path: Path) -> None:
    oracle_path = Path(__file__).with_name("staircase_checkpoint_oracle.cpp")
    binary = tmp_path / "staircase-checkpoint-oracle"
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(oracle_path),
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
    for pair in SIGNED_PAIRS:
        assert bounded_ring_terminal(pair) == reference[pair % H], pair
        assert (
            bounded_ring_terminal(pair, inverse_checkpoint=True) == reference[pair % H]
        ), pair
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

    from number_compiler.arithmetic.automata.staircase_ring import checkpoint_terminal

    result = subprocess.run(
        [str(binary), "--ticks", *(str(tick) for tick in (*TICKS, *range(0, H, 4000)))],
        capture_output=True,
        text=True,
        check=True,
        timeout=15,
    )
    ticks_reference = {
        int(index): bytes(int(digit) for digit in word)
        for index, word in (line.split() for line in result.stdout.splitlines())
    }
    from number_compiler.arithmetic.automata.staircase_ring import checkpoint_data

    packed = checkpoint_data()
    assert packed is not None
    for index, tick in enumerate((*range(0, H, 4000), H)):
        chunk = packed[5 * index : 5 * index + 5]
        assert (
            bytes(d for b in chunk for d in (b >> 4, b & 15)) == ticks_reference[tick]
        )
    # The physical numeral is the reverse of the internal word.
    assert ticks_reference[H][::-1] == bytes((8, 7, 6, 5, 4, 3, 2, 1, 0, 9))
    for tick in TICKS:
        tick_ledger = ResourceLedger()
        assert (
            checkpoint_terminal(tick, tick_ledger) == ticks_reference[tick % (2 * H)]
        ), tick
        phase = tick % H
        lower = phase // 4000 * 4000
        upper = min(lower + 4000, H)
        expected_steps = min(phase - lower, upper - phase)
        assert (
            tick_ledger.counters.get("reflected_strip_staircase_local_sheets", 0)
            == expected_steps
        )


def test_corrupt_or_missing_table_falls_back(monkeypatch: pytest.MonkeyPatch) -> None:
    from number_compiler.arithmetic.automata import staircase_ring as ring

    ring.checkpoint_data.cache_clear()
    data = ring.checkpoint_data()
    assert data is not None

    class FakeResource:
        def __init__(self, payload: bytes | None) -> None:
            self.payload = payload

        def joinpath(self, *_parts: str) -> FakeResource:
            return self

        def open(self, mode: str) -> BytesIO:
            assert mode == "rb"
            if self.payload is None:
                raise OSError("resource missing")
            return BytesIO(self.payload)

    try:
        for payload in (data[:25] + bytes((data[25] ^ 1,)) + data[26:], None):
            with monkeypatch.context() as patch:
                patch.setattr(ring, "files", Mock(return_value=FakeResource(payload)))
                ring.checkpoint_data.cache_clear()
                assert ring.checkpoint_data() is None
                assert ring.bounded_ring_terminal(1000) is None
                assert ring.bounded_ring_terminal(-65, inverse_checkpoint=True) is None
                assert ring.bounded_ring_terminal(1) is not None
    finally:
        ring.checkpoint_data.cache_clear()
