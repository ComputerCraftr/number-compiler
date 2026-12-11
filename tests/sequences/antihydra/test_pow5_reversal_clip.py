"""Exact, source-bound reversal reuse for bounded reciprocal clips."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler.arithmetic.fields.ordered_matrix import ordered_decimal_continuant
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_cf_reciprocal_tile import ReciprocalTile
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlockSource,
)


def forbidden(*_args: object, **_kwargs: object) -> Never:
    raise AssertionError("reversed content reopened its product")


def test_reversal_clip_reuses_only_exact_source_content(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_REVERSAL_CLIP", "1")
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.next_block(4, 1000)
        source.next_block(4, 1000)
        block = source.next_block(4, 1000)
        start = len(str(5**9)) + 2
        first = block.segment(start, 2)
        assert first == ordered_decimal_continuant(bytes([6, 5]))
        with monkeypatch.context() as patch:
            patch.setattr(ReciprocalTile, "segment", forbidden)
            assert block.segment(start + 1, 2) == ordered_decimal_continuant(
                bytes([5, 6])
            )
        source.next_block(1, 1000)
        with pytest.raises(ValueError, match="stale or foreign"):
            block.segment(start, 2)
    assert ledger.nodes == ledger.entries == 0


def test_reversal_clip_refusal_uses_exact_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_REVERSAL_CLIP", "1")
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.next_block(4, 1000)
        source.next_block(4, 1000)
        block = source.next_block(4, 1000)
        ledger.tighten_limits(ledger.nodes, None)
        start = len(str(5**9)) + 2
        assert block.segment(start, 2) == ordered_decimal_continuant(bytes([6, 5]))
        assert block.segment(start + 1, 2) == ordered_decimal_continuant(bytes([5, 6]))
    assert ledger.nodes == ledger.entries == 0


def test_reversal_clip_source_exception_releases_reservation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_REVERSAL_CLIP", "1")
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.next_block(4, 1000)
        source.next_block(4, 1000)
        block = source.next_block(4, 1000)
        reserved = ledger.nodes
        start = len(str(5**9)) + 2
        with monkeypatch.context() as patch:
            patch.setattr(ReciprocalTile, "segment", forbidden)
            with pytest.raises(AssertionError, match="reopened"):
                block.segment(start, 2)
        assert ledger.nodes == reserved
        assert block.segment(start, 2) == ordered_decimal_continuant(bytes([6, 5]))
    assert ledger.nodes == ledger.entries == 0


def test_reversal_clip_matches_all_bounded_row_intervals(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_REVERSAL_CLIP", "1")
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.next_block(4, 1000)
        source.next_block(4, 1000)
        block = source.next_block(4, 1000)
        word = "".join(str(5**n) for n in range(9, 13))
        for length in range(1, 8):
            for start in range(len(word) - length + 1):
                digits = bytes(int(digit) for digit in word[start : start + length])
                assert block.segment(start, length) == ordered_decimal_continuant(
                    digits
                )
    assert ledger.nodes == ledger.entries == 0


def test_reversal_key_charge_follows_replacement_and_reacquisition(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_REVERSAL_CLIP", "1")
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.next_block(4, 1000)
        source.next_block(4, 1000)
        block = source.next_block(4, 1000)
        start = len(str(5**9)) + 2
        block.segment(start, 2)
        keyed = ledger.nodes
        monkeypatch.delenv("NUMBER_COMPILER_ENABLE_CF_REVERSAL_CLIP")
        block.segment(start + 1, 2)
        unkeyed = ledger.nodes
        assert unkeyed < keyed
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_REVERSAL_CLIP", "1")
        block.segment(start, 2)
        assert ledger.nodes == keyed
        with monkeypatch.context() as patch:
            patch.setattr(ReciprocalTile, "segment", forbidden)
            assert block.segment(start + 1, 2) == ordered_decimal_continuant(
                bytes([5, 6])
            )
        # A clip crossing the row boundary cannot acquire a one-row key.
        block.segment(len(str(5**9)) - 1, 2)
        assert ledger.nodes == unkeyed
        block.segment(start, 2)
        assert ledger.nodes == keyed
    assert ledger.nodes == ledger.entries == 0
