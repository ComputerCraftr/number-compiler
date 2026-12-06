"""Installed positive native tile and compact-source controls."""

from __future__ import annotations

import json
import sys
from contextlib import ExitStack
from itertools import islice
from unittest.mock import patch

from number_compiler.hashlife.tiles.tiles import TileArena
from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.sequences.comma.cycle_entry_readout import (
    CycleEntryCut,
    ScaledEntryOffset,
)
from number_compiler.sequences.comma.entry_decimal import EntryOffsetCut
from number_compiler.sequences.comma.native_tile_receiver import native_decimal_kernel
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease


def text_band(text: str, start: int, count: int) -> tuple[int, ...]:
    return tuple(
        int(text[-i - 1]) if i < len(text) else 0 for i in range(start, start + count)
    )


def forbid_endpoint(native: bool) -> ExitStack:
    stack = ExitStack()
    for owner, name in (
        (RankFreeCommaTerm, "resolve_index"),
        (SourceCycleLease, "nth"),
        (TileArena, "point"),
        (TileArena, "join"),
    ):
        stack.enter_context(
            patch.object(owner, name, side_effect=AssertionError(f"unwanted {name}"))
        )
    if native:
        stack.enter_context(
            patch.object(
                EntryOffsetCut,
                "word",
                side_effect=AssertionError("native tile decoded scalar digits first"),
            )
        )
    return stack


def check_native_mixed(index: int, expected: str) -> None:
    owner = RankFreeCommaTerm(index, shared_cache=False)
    try:
        with forbid_endpoint(True):
            assert owner.read_digit_band(400, 16) == text_band(expected, 400, 16)
            calls = owner.ledger.counters["comma_decimal_native_tile_builds"]
            assert calls > 0
            assert owner.digit(407) == text_band(expected, 407, 1)[0]
            assert owner.ledger.counters["comma_decimal_native_tile_builds"] == calls
            assert owner.ledger.counters["comma_decimal_native_tile_hits"] > 0
            assert owner.read_digit_band(409, 27) == text_band(expected, 409, 27)
            assert owner.read_digit_band(len(expected) - 5, 16) == text_band(
                expected, len(expected) - 5, 16
            )
            stream = owner.iter_digits()
            try:
                assert tuple(islice(stream, 33)) == text_band(expected, 0, 33)
            finally:
                stream.close()
            assert owner.render_decimal(max_bits=4096) == expected
            assert owner.ledger.counters["comma_decimal_render_digits"] == len(expected)
            assert owner.ledger.counters.get("comma_writer_completions", 0) == 0
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def check_signed_collar(index: int, expected: str) -> None:
    owner = RankFreeCommaTerm(index, shared_cache=False)
    try:
        with forbid_endpoint(True):
            assert owner.read_digit_band(0, 16) == text_band(expected, 0, 16)
            assert owner.read_digit_band(400, 16) == (9,) * 16
            assert owner.read_digit_band(len(expected) - 3, 16) == text_band(
                expected, len(expected) - 3, 16
            )
            assert owner.ledger.counters["comma_decimal_native_tile_builds"] > 0
            assert owner.ledger.counters["comma_decimal_native_run_words"] > 0
            assert owner.render_decimal(max_bits=4096) == expected
    finally:
        owner.close()


def check_compressed(native: bool) -> None:
    # The case t=7*10**900-41 has phase 9. Its literal last nine
    # increments are 31,41,...,91,1,11, yielding the bounded collar -1858.
    value = 10**1853 + 322 * 10**900 - 1858
    expected = str(value)
    owner = RankFreeCommaTerm.from_cycle_entry(1, ScaledEntryOffset(7, 900, -41))
    assert owner is not None
    try:
        with (
            forbid_endpoint(native),
            patch.object(
                CycleEntryCut,
                "packed_value",
                side_effect=AssertionError("opened a legacy word"),
            ),
        ):
            for start in range(16, 885, 16):
                assert owner.read_digit_band(start, 16) == (9,) * 16
            for start in (0, 450, 893, 902, 1848, 1854):
                assert owner.read_digit_band(start, 16) == text_band(
                    expected, start, 16
                )
            assert owner.digit(900) == 1
            stream = owner.iter_digits()
            try:
                assert tuple(islice(stream, 23)) == text_band(expected, 0, 23)
            finally:
                stream.close()
            assert owner.render_decimal(max_bits=7000) == expected
            assert owner.ledger.counters.get("comma_writer_completions", 0) == 0
            assert owner.ledger.counters["comma_decimal_entry_band_builds"] == 1
            assert owner.ledger.counters["comma_decimal_entry_band_reads"] == 62
            assert "comma_decimal_native_tile_builds" not in owner.ledger.counters
            assert "comma_decimal_affine_tile_hits" not in owner.ledger.counters
            clear_process_cache()
            try:
                owner.digit(0)
            except PermissionError:
                pass
            else:
                raise AssertionError("stale Entry cut survived process reset")
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def main() -> None:
    backend = sys.argv[1]
    data = json.load(sys.stdin)
    kernel = native_decimal_kernel()
    if backend == "absent":
        assert kernel is None
    else:
        assert kernel is not None and kernel.backend() == backend
        assert kernel.pack_collar(b"", 0, 0, b"", 1, 0) == 0
        assert kernel.render_word(0, 1) == b"0"
        # The same local seam is not a complete weighted future action.
        lower = kernel.weighted_arc(5, 0, 40, 1)
        upper = kernel.weighted_arc(5, 60, 40, 1)
        assert lower[:4] == upper[:4] == (0, 20, 2, 60)
        assert (10**6 + lower[11]) // lower[12] == 33334
        assert (10**6 + upper[11]) // upper[12] == 33332
        assert kernel.weighted_arc(5, 1, 0, 0)[-1] == 1
        mixed_index, mixed_value = data["mixed"]
        check_native_mixed(int(mixed_index), mixed_value)
        collar_index, collar_value = data["collar"]
        check_signed_collar(int(collar_index), collar_value)
    check_compressed(kernel is not None)


if __name__ == "__main__":
    main()
