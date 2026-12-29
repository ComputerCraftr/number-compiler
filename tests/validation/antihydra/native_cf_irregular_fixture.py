"""Check installed reciprocal cylinder cuts through issued row actions."""

from __future__ import annotations

import json
import os
from collections.abc import Callable
from contextlib import redirect_stdout
from importlib.metadata import distribution
from io import StringIO
from typing import Protocol
from unittest.mock import patch

from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    append_decimal_digits,
    ordered_decimal_continuant,
)
from number_compiler.sequences.antihydra import mahler_cf_low_period as low
from number_compiler.sequences.antihydra import mahler_cf_packed_segment as packed
from number_compiler.sequences.antihydra import mahler_cf_reciprocal_tile as tiles
from number_compiler.sequences.antihydra import mahler_pow5_ordered_blocks as blocks
from number_compiler.sequences.antihydra.mahler_cf_low_period import settled_interval


class _RunCLI(Protocol):
    def __call__(self, args: list[str], *, shared_cache: bool) -> int: ...


def _check_spatial_suffix(run: _RunCLI, args_prefix: list[str]) -> None:
    for cap, exit_code in ((539, 3), (540, 0)):
        args = [*args_prefix, "4096", "--continued-fraction-max-coefficients", str(cap)]
        reference = None
        reference_decoded = 0
        for minimum, expect_reuse in ((33, False), (18, True)):
            with (
                patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_CF_RECIPROCAL": "0"}),
                patch.object(blocks, "_PACKED_ORDERED_MIN_WIDTH", minimum),
                patch.object(
                    blocks,
                    "ordered_decimal_continuant",
                    wraps=ordered_decimal_continuant,
                ) as decimal,
                patch.object(
                    packed, "append_decimal_digits", wraps=append_decimal_digits
                ) as head,
                patch.object(
                    packed, "settled_interval", wraps=settled_interval
                ) as tail,
                redirect_stdout(StringIO()) as output,
            ):
                assert run(args, shared_cache=False) == exit_code
            packet = json.loads(output.getvalue())
            decoded = sum(
                len(call.args[0])
                for call in (*decimal.call_args_list, *head.call_args_list)
            )
            if expect_reuse:
                assert packet == reference
                assert (
                    head.call_count and tail.call_count and decoded < reference_decoded
                )
            else:
                assert head.call_count == tail.call_count == 0
                reference, reference_decoded = packet, decoded


def main() -> None:
    os.environ["NUMBER_COMPILER_ENABLE_CF_RECIPROCAL"] = "1"
    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    args_prefix = [
        "antihydra",
        "--nth",
        "0",
        "--no-value",
        "--format",
        "json",
        "--info",
        "arithmetic.continued-fraction",
        "--safety-horizon",
    ]

    hits: list[tuple[int, int]] = []
    original = tiles.ReciprocalTile.segment

    def forbidden(*_args: object) -> int:
        raise AssertionError("issued irregular head reopened source digits")

    def segment(tile: tiles.ReciprocalTile, start: int, length: int) -> Matrix2:
        if tile.sealed and tile.first_exponent == 26 and start >= tile.widths[0]:
            assert tile.last_prefixes is not None
            with patch.object(tiles, "reciprocal_row_interval", forbidden):
                result = original(tile, start, length)
            hits.append((start, length))
            return result
        return original(tile, start, length)

    opens: list[tuple[int, int, int]] = []
    requested_clips: set[tuple[int, int]] = set()
    settled_clips: set[tuple[int, int]] = set()
    raw_interval = tiles.reciprocal_row_interval

    def row_interval(q: int, row: int, width: int, start: int, count: int) -> int:
        assert (row, start, count) == (2, 0, 1)
        opens.append((row, start, count))
        return raw_interval(q, row, width, start, count)

    def boundary_segment(
        tile: tiles.ReciprocalTile, start: int, length: int
    ) -> Matrix2:
        if tile.sealed and tile.first_exponent == 34:
            clip = (start, length)
            assert clip not in requested_clips, (
                "the final tile requested an issued clip twice"
            )
            requested_clips.add(clip)
            if clip == (0, 50):
                assert tile.widths == (24, 25, 26, 26) and len(tile.row_prefixes) == 4
                with patch.object(tiles, "reciprocal_row_interval", row_interval):
                    return original(tile, start, length)
        return original(tile, start, length)

    original_checked_segment = blocks.Pow5OrderedBlockSource.checked_segment

    def settled_checked_segment(
        owner: blocks.Pow5OrderedBlockSource,
        block: blocks.Pow5OrderedBlock,
        epoch: int,
        start: int,
        length: int,
    ) -> Matrix2:
        if horizon != 256 or (start, length) != (0, 3):
            return original_checked_segment(owner, block, epoch, start, length)
        geometry = tiles.ReciprocalTile.settled_interior_geometry
        issued: list[tuple[int, int] | None] = []

        def observe_geometry(
            tile: tiles.ReciprocalTile, begin: int, count: int
        ) -> tuple[int, int] | None:
            result = geometry(tile, begin, count)
            if tile.sealed and tile.first_exponent == 9 and (begin, count) == (0, 3):
                issued.append(result)
            return result

        reserve_calls: list[int] = []
        original_forward = low.low_interval_response

        def forward_response(
            exponent: int,
            width: int,
            trailing: int,
            *,
            reserve_bits: Callable[[int], None],
        ) -> Matrix2:
            def reserve(bits: int) -> None:
                reserve_calls.append(bits)
                reserve_bits(bits)

            return original_forward(exponent, width, trailing, reserve_bits=reserve)

        with (
            patch.object(
                tiles.ReciprocalTile, "settled_interior_geometry", observe_geometry
            ),
            patch.object(tiles, "reciprocal_row_interval", wraps=raw_interval) as read,
            patch.object(
                low, "low_interval_response", side_effect=forward_response
            ) as forward,
        ):
            matrix = original_checked_segment(owner, block, epoch, start, length)
        if not issued:
            return matrix
        assert issued == [(9, 4)]
        assert read.call_count == 0
        assert [call.args for call in forward.call_args_list] == [(9, 3, 4)]
        assert reserve_calls == [32 * (3 + 4 + (9).bit_length() + 128)]
        assert matrix == ordered_decimal_continuant(map(int, str(5**9)[:3]))
        settled_clips.add((start, length))
        return matrix

    def settled_segment(tile: tiles.ReciprocalTile, start: int, length: int) -> Matrix2:
        if not tile.sealed or tile.first_exponent != 9 or (start, length) != (3, 2):
            return original(tile, start, length)
        with (
            patch.object(tiles, "reciprocal_row_interval", wraps=raw_interval) as read,
            patch.object(tiles, "settled_interval", wraps=settled_interval) as settled,
        ):
            matrix = original(tile, start, length)
        assert read.call_count == 0
        assert [call.args for call in settled.call_args_list] == [(9, 2, 2)]
        assert matrix == ordered_decimal_continuant(map(int, str(5**9)[3:5]))
        settled_clips.add((start, length))
        return matrix

    for horizon, count, check in (
        (256, 36, settled_segment),
        (2048, 269, segment),
        (3584, 471, boundary_segment),
    ):
        args = [*args_prefix, str(horizon)]
        with (
            patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_CF_CONTINUANT": "0"}),
            redirect_stdout(StringIO()) as portable,
        ):
            assert run(args, shared_cache=False) == 0
        with (
            patch.dict(os.environ, {"NUMBER_COMPILER_ENABLE_CF_CONTINUANT": "1"}),
            patch.object(tiles.ReciprocalTile, "segment", check),
            patch.object(
                blocks.Pow5OrderedBlockSource,
                "checked_segment",
                settled_checked_segment,
            ),
            redirect_stdout(StringIO()) as native,
        ):
            assert run(args, shared_cache=False) == 0
        assert native.getvalue() == portable.getvalue()
        packet = json.loads(native.getvalue())["info"]["arithmetic.continued-fraction"]
        assert packet["coefficient_count"] == count
    assert (28, 5) in hits
    assert opens == [(2, 0, 1)]
    assert settled_clips == {(0, 3), (3, 2)}
    _check_spatial_suffix(run, args_prefix)
    print(f"{len(hits)} installed irregular clips and 2 reused complete rows")


if __name__ == "__main__":
    main()
