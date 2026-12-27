"""Check the installed forward full-suffix consumer and its source budget."""

import sys
from dataclasses import replace
from inspect import getattr_static
from pathlib import Path
from unittest.mock import patch

import number_compiler
from number_compiler.arithmetic.fields import dyadic_unit_phase
from number_compiler.arithmetic.fields.ordered_matrix import Matrix2
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_cf_low_period as low
from number_compiler.sequences.antihydra import mahler_cf_reciprocal_tile as tile_owner
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlockSource,
)

assert (
    Path(number_compiler.__file__).resolve().is_relative_to(Path(sys.prefix).resolve())
)


def literal_action(word: str) -> Matrix2:
    a, b, c, d = 1, 0, 0, 1
    for digit in word:
        coefficient = int(digit) + 1
        a, b, c, d = a * coefficient + b, a, c * coefficient + d, c
    return Matrix2((a, b, c, d))


for exponent in (28, 30, 31, 32):
    row = str(5**exponent)
    for width in (7, 12, 16, 17):
        ledger = ResourceLedger()
        with Pow5OrderedBlockSource(
            ledger, reciprocal=True, shared_cache=False
        ) as source:
            for _ in range(exponent - 1):
                source.next_block(1, 100)
            source.next_block(1, len(row) - width)
            block = source.next_block(1, width, prefix_limit=1)
            with (
                patch.object(
                    low, "low_interval_response", wraps=low.low_interval_response
                ) as action,
                patch.object(
                    dyadic_unit_phase,
                    "known_exponent_unit_suffix",
                    wraps=dyadic_unit_phase.known_exponent_unit_suffix,
                ) as source_phase,
                patch.object(
                    tile_owner,
                    "reciprocal_row_interval",
                    wraps=tile_owner.reciprocal_row_interval,
                ) as fallback,
            ):
                expected = literal_action(row[-width:])
                assert block.product == expected
                assert block.segment(0, width) == expected
                if width <= 16:
                    assert action.call_count == 2
                    assert all(
                        call.args == (exponent, width, 0)
                        for call in action.call_args_list
                    )
                    assert fallback.call_count == 0
                    assert source_phase.call_count == 2
                    assert all(
                        call.args == (5, exponent - width, width)
                        and call.kwargs == {"max_bits": width}
                        for call in source_phase.call_args_list
                    )
                    assert ledger.counters[
                        "mahler-cf-ordered-interval_temporal_scratch_peak_bits"
                    ] == 32 * (width + exponent.bit_length() + 128)
                else:
                    assert action.call_count == 0
                    assert source_phase.call_count == 0
                    assert fallback.call_count > 0
                try:
                    forged_product = replace(block, _epoch=-1).product
                except ValueError as error:
                    assert "stale or foreign" in str(error)
                else:
                    raise AssertionError(
                        f"forged source epoch was accepted: {forged_product}"
                    )
            if exponent == 31 and width == 12:
                assert row[-width:].startswith("0")
                assert expected != literal_action(row[-width:][::-1])
                tile = getattr_static(source, "_tile")
                assert tile is not None
                original = tile.first_exponent
                assert type(original) is int
                object.__setattr__(tile, "first_exponent", original + 1)
                try:
                    with patch.object(
                        low,
                        "low_interval_response",
                        side_effect=AssertionError("unauthenticated source action"),
                    ):
                        try:
                            invalid_product = block.product
                        except ValueError as error:
                            assert "source binding changed" in str(error)
                        else:
                            raise AssertionError(
                                f"altered source exponent was accepted: {invalid_product}"
                            )
                finally:
                    object.__setattr__(tile, "first_exponent", original)
                source.next_block(1, 100)
                try:
                    invalid_product = block.product
                except ValueError as error:
                    assert "stale or foreign" in str(error)
                else:
                    raise AssertionError(
                        f"advanced source retained an old block: {invalid_product}"
                    )
        assert ledger.nodes == ledger.entries == 0

ledger = ResourceLedger()
with Pow5OrderedBlockSource(ledger, reciprocal=True, shared_cache=False) as source:
    for _ in range(29):
        source.next_block(1, 100)
    row = str(5**30)
    source.next_block(1, len(row) - 12)
    block = source.next_block(1, 12, prefix_limit=1)
    retained = ledger.nodes
    ledger.tighten_limits(retained, ledger.max_cache_entries)
    with patch.object(
        dyadic_unit_phase,
        "known_exponent_unit_suffix",
        side_effect=AssertionError("unfunded forward action"),
    ):
        assert block.product == literal_action(row[-12:])
    assert ledger.nodes == retained
assert ledger.nodes == ledger.entries == 0
