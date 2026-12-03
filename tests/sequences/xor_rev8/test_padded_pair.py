"""Physical controls for the bounded paired transfer."""

from __future__ import annotations

from random import Random

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.padded_pair import (
    PaddedEntrySource,
    PaddedPairSource,
    issue_padded_pair,
)
from tests.sequences.xor_rev8.literal import xor_oct_step


def _check_literal_rows(
    source: PaddedPairSource,
    value: int,
    ticks: int,
    columns: int,
    ledger: ResourceLedger,
    *,
    fixed_width: int | None = None,
) -> None:
    for tick in range(ticks):
        if fixed_width is not None:
            assert (value.bit_length() + 2) // 3 == fixed_width
        assert source.bit_length(tick) == value.bit_length()
        expected = tuple((value >> (3 * i)) & 7 for i in range(columns))
        assert source.band(tick, 0, columns, ledger) == expected
        value = xor_oct_step(value, 2)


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
        _check_literal_rows(source, value, 24, width + 2, ResourceLedger())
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
            _check_literal_rows(source, value, 13, width + 2, ledger, fixed_width=width)
            large = 10**100
            assert source.band(large, 0, width + 2, ledger) == source.band(
                2 + (large - 2) % 6, 0, width + 2, ledger
            )


def test_two_step_entry_transports_normalized_width_and_closed_successor() -> None:
    random = Random(981742)
    count = 0
    for _ in range(200):
        size = random.randrange(2, 12)
        frame = (
            random.randrange(1, 8),
            *(random.randrange(8) for _ in range(size - 2)),
            random.randrange(1, 8),
        )
        width = 2 * size + 12
        seed = int("".join(map(str, frame)) + "0" * (width - size), 8)
        if issue_padded_pair(seed, 3 * (width + 1), ResourceLedger()) is not None:
            continue
        ledger = ResourceLedger()
        scratch = ledger.register("padded-entry-test", "temporary_work")
        source = issue_padded_pair(seed, 3 * (width + 1), ledger, scratch=scratch)
        if not isinstance(source, PaddedEntrySource):
            continue
        count += 1
        _check_literal_rows(source, seed, 25, width + 2, ledger)
        assert ledger.nodes == ledger.entries == 0
    assert count > 60


def test_two_step_entry_handles_birth_trim_and_zero() -> None:
    padding = "0" * 24
    for head, width_change in (("20", 1), ("521", -2), ("520", None)):
        seed = int(head + padding, 8)
        ledger = ResourceLedger()
        scratch = ledger.register("padded-entry-test", "temporary_work")
        issued = issue_padded_pair(
            seed, 3 * (len(head) + len(padding) + 1), ledger, scratch=scratch
        )
        assert isinstance(issued, PaddedEntrySource)
        value = seed
        for _ in range(2):
            value ^= 2 * int(format(value, "o")[::-1], 8)
        if width_change is None:
            assert value == 0 and issued.successor is None
            assert issued.band(10**50, 0, 20, ledger) == (0,) * 20
        else:
            assert len(format(value, "o")) == len(head) + len(padding) + width_change
            assert issued.successor is not None
            assert issued.bit_length(2) == value.bit_length()
