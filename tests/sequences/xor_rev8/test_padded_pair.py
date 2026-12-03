"""Physical controls for the bounded paired transfer."""

from __future__ import annotations

from random import Random

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.padded_pair import issue_padded_pair


def test_padded_sources_match_literal_rows_and_widths() -> None:
    random = Random(572118)
    accepted = 0
    for _ in range(150):
        frame = [random.randrange(1, 8)] + [random.randrange(8) for _ in range(8)]
        width = 2 * len(frame) + 8
        value = int("".join(map(str, frame)) + "0" * (width - len(frame)), 8)
        source = issue_padded_pair(value, 3 * width, ResourceLedger())
        if source is None:
            continue
        accepted += 1
        for tick in range(24):
            assert source.bit_length(tick) == value.bit_length()
            expected = tuple((value >> (3 * i)) & 7 for i in range(width + 2))
            assert source.band(tick, 0, width + 2, ResourceLedger()) == expected
            value ^= 2 * int(format(value, "o")[::-1], 8)
    assert accepted > 30


def test_padded_source_refuses_shrinking_head_and_tight_width() -> None:
    shrinking = int("52" + "0" * 18, 8)
    value = shrinking ^ (2 * int(format(shrinking, "o")[::-1], 8))
    value ^= 2 * int(format(value, "o")[::-1], 8)
    assert len(format(value, "o")) == 1
    assert issue_padded_pair(shrinking, 60, ResourceLedger()) is None
    seed = int("41" + "0" * 18, 8)
    assert issue_padded_pair(seed, seed.bit_length() - 1, ResourceLedger()) is None


def test_all_two_digit_heads_and_odd_fringes() -> None:
    width = 12
    ledger = ResourceLedger()
    for first in range(1, 8):
        for second in range(8):
            value = (first * 8 + second) << (3 * (width - 2))
            source = issue_padded_pair(value, 3 * width, ResourceLedger())
            admitted = not (first & 2 or (first == 5 and second & 2))
            assert (source is not None) == admitted
            if source is None:
                continue
            for tick in range(13):
                assert (value.bit_length() + 2) // 3 == width
                assert source.bit_length(tick) == value.bit_length()
                assert source.band(tick, 0, width + 2, ledger) == tuple(
                    (value >> (3 * i)) & 7 for i in range(width + 2)
                )
                value ^= 2 * int(format(value, "o")[::-1], 8)
            large = 10**100
            assert source.band(large, 0, width + 2, ledger) == source.band(
                2 + (large - 2) % 6, 0, width + 2, ledger
            )
