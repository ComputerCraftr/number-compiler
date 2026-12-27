"""Independent chronological oracles for bounded ordered ×5 actions."""

from collections.abc import Iterator
from dataclasses import replace
from fractions import Fraction
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.carry_spacetime_trace import Pow5SpatialTrace
from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    MatrixEntries,
    append_decimal_digits,
)
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.sequences.antihydra.mahler_cf_reciprocal_tile import ReciprocalTile
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlock,
    Pow5OrderedBlockSource,
)


def literal_action(word: str) -> Matrix2:
    value = Matrix2.identity()
    for digit in word:
        value = value.multiply(Matrix2.digit(int(digit) + 1))
    return value


def literal_segment(tile: ReciprocalTile, begin: int, length: int) -> Matrix2:
    digits = "".join(str(tile.quotient * 5**row) for row in range(len(tile.widths)))
    start = tile.start + begin
    return literal_action(digits[start : start + length])


def test_reciprocal_interior_uses_bound_forward_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.antihydra import mahler_cf_reciprocal_tile as owner

    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True, shared_cache=False) as source:
        for _ in range(29):
            source.next_block(1, 100)
        block = source.next_block(2, 100, prefix_limit=1)
        words = (str(5**30), str(5**31))
        original = owner.reciprocal_row_interval
        calls: list[int] = []

        def observed(q: int, t: int, width: int, start: int, count: int) -> int:
            calls.append(t)
            return original(q, t, width, start, count)

        monkeypatch.setattr(owner, "reciprocal_row_interval", observed)
        for row, word in enumerate(words):
            start = len(word) - 12
            position = start + (len(words[0]) if row else 0)
            assert block.segment(position, 4) == literal_action(word[start : start + 4])
        assert calls == []
        edge = len(words[0]) - 2
        assert block.segment(edge, 4) == literal_action(words[0][-2:] + words[1][:2])
        assert calls
        with pytest.raises(ValueError, match="stale or foreign"):
            replace(block, _epoch=-1).segment(3, 4)
        source.next_block(1, 100)
        with pytest.raises(ValueError, match="stale or foreign"):
            block.segment(3, 4)
    assert ledger.nodes == ledger.entries == 0


def test_reciprocal_interior_reserves_before_action() -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True, shared_cache=False) as source:
        for _ in range(29):
            source.next_block(1, 100)
        block = source.next_block(1, 100, prefix_limit=1)
        retained = ledger.nodes
        ledger.tighten_limits(retained, ledger.max_cache_entries)
        with pytest.raises(BlockContextBudgetExceeded):
            block.segment(len(str(5**30)) - 12, 4)
        assert ledger.nodes == retained


def _assert_all_segments(block: Pow5OrderedBlock, word: str, *, first: int = 0) -> None:
    for start in range(first, len(word) + 1):
        for end in range(start, len(word) + 1):
            assert block.segment(start, end - start) == literal_action(word[start:end])


@pytest.mark.parametrize("spatial,reciprocal", [(True, False), (False, True)])
def test_first_decisive_cut_within_125(spatial: bool, reciprocal: bool) -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(
        ledger, spatial=spatial, reciprocal=reciprocal
    ) as source:
        source.next_block(1, 1)
        source.next_block(1, 2)
        row = source.next_block(1, 3)
        assert row.segment(1, 1) == Matrix2.digit(3)
        assert row.segment(2, 1) == Matrix2.digit(6)
        assert row.segment(1, 2).entries == (19, 3, 6, 1)
        # The live cylinder uses reciprocals of the ordinary CF endpoints.
        for target, expected in ((Fraction(2, 5), 2), (Fraction(10, 23), 3)):
            for length in range(1, 4):
                q, previous_q, p, previous_p = row.prefix(length).entries
                low, high = sorted(
                    (Fraction(p, q), Fraction(p + previous_p, q + previous_q))
                )
                inside = low <= target <= high
                assert inside == (length < expected)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("shared", [False, True])
@pytest.mark.parametrize("rows", [1, 2, 3, 4, 8])
def test_ordered_blocks_preserve_every_row_and_prefix(shared: bool, rows: int) -> None:
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5OrderedBlockSource(ledger, shared_cache=shared) as source:
        first = 1
        for _ in range(5):
            block = source.next_block(rows, 100_000)
            word = "".join(str(5**exponent) for exponent in range(first, first + rows))
            assert block.coefficient_count == len(word)
            assert block.product == literal_action(word)
            for count in range(len(word) + 1):
                assert block.prefix(count) == literal_action(word[:count])
            first += rows
    assert ledger.nodes == ledger.entries == 0


def test_spatial_width_exit_preserves_the_next_physical_row(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    widths: list[int] = []
    issue = Pow5SpatialTrace.issue

    def observe(
        trace: Pow5SpatialTrace, source: int, width: int, span: int
    ) -> tuple[tuple[int, int], ...]:
        widths.append(width)
        return issue(trace, source, width, span)

    monkeypatch.setattr(Pow5SpatialTrace, "issue", observe)
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        for exponent in range(1, 49):
            block = source.next_block(1, 40)
            word = str(5**exponent)
            assert block.coefficient_count == len(word)
            assert block.product == literal_action(word)
    assert max(widths) == 32
    assert ledger.nodes == ledger.entries == 0


def test_wide_spatial_fallback_keeps_partial_row_and_ordered_action(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.antihydra.mahler_cf_row_planning import (
        geometric_rows,
    )

    admissions: list[tuple[int, int, int]] = []

    def observe(value: int, rows: int, width: int) -> Iterator[tuple[int, int]]:
        admissions.append((value, rows, width))
        return geometric_rows(value, rows, width)

    monkeypatch.setattr(
        Pow5OrderedBlockSource, "_geometric_rows", staticmethod(observe)
    )
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        for _ in range(1, 46):
            source.next_block(1, 40)
        row = str(5**46)
        assert len(row) == 33 and "0" in row
        assert source.next_block(1, 7).product == literal_action(row[:7])
        original_offset = object.__getattribute__(source, "_offset")
        assert original_offset == 7
        object.__setattr__(source, "_offset", 8)
        with pytest.raises(ValueError, match="source.*binding changed"):
            source.next_block(2, 50)
        object.__setattr__(source, "_offset", original_offset)
        next_row = str(5**47)
        expected = row[7:] + next_row[: 50 - len(row[7:])]
        block = source.next_block(2, 50)
        assert block.coefficient_count == len(expected)
        assert block.product == literal_action(expected)
        assert block.segment(5, 17) == literal_action(expected[5:22])
        assert tuple(value % 5 for value in block.product.entries) == tuple(
            value % 5 for value in literal_action(expected).entries
        )
        assert tuple(value % 25 for value in block.product.entries) == tuple(
            value % 25 for value in literal_action(expected).entries
        )
        assert admissions == [(5**46, 1, 34)]
        assert source.next_block(1, 40).product == literal_action(next_row[24:])
    assert ledger.nodes == ledger.entries == 0


def test_clipped_row_resumes_without_skipping_digits() -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger) as source:
        word = "".join(str(5**exponent) for exponent in range(1, 15))
        position = 0
        previous = None
        for budget in (1, 3, 2, 7, 11, 1, 4):
            block = source.next_block(8, budget)
            emitted = block.coefficient_count
            assert 1 <= emitted <= budget
            assert block.product == literal_action(word[position : position + emitted])
            position += emitted
            if previous is not None:
                with pytest.raises(ValueError, match="stale or foreign"):
                    _ = previous.product
            previous = block
    assert ledger.nodes == ledger.entries == 0


def test_foreign_or_stale_block_and_bad_lengths_are_rejected() -> None:
    with Pow5OrderedBlockSource(ResourceLedger()) as source:
        block = source.next_block(2, 10)
        with Pow5OrderedBlockSource(ResourceLedger()) as other:
            with pytest.raises(ValueError, match="stale or foreign"):
                _ = replace(block, _owner=other).product
        with pytest.raises(ValueError, match="stale or foreign"):
            _ = replace(block).product
        for invalid in (-1, block.coefficient_count + 1):
            with pytest.raises(ValueError):
                block.prefix(invalid)
            with pytest.raises(ValueError):
                block.segment(invalid, 0)
        with pytest.raises(ValueError):
            block.segment(block.coefficient_count, 1)
    with pytest.raises(RuntimeError, match="closed"):
        _ = block.product


@pytest.mark.parametrize("shared", [False, True])
def test_ordered_block_rejects_reused_slp_node_id(shared: bool) -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, shared_cache=shared) as source:
        block = source.next_block(1, 1)
        assert block.product == literal_action("5")
        arenas = cast(
            tuple[LedgerSLPArena, LedgerSLPArena],
            object.__getattribute__(source, "_arenas"),
        )
        arena = arenas[cast(int, object.__getattribute__(source, "_active"))]
        old_root = cast(int, object.__getattribute__(source, "_root"))
        arena.rollback_unpublished_suffix(1)
        assert arena.terminal(9) == old_root
        assert arena.nodes[old_root].symbol == 9

        with pytest.raises(ValueError, match="source arena is stale"):
            _ = block.coefficient_count
        with pytest.raises(ValueError, match="source arena is stale"):
            _ = block.product
        with pytest.raises(ValueError, match="source arena is stale"):
            block.segment(0, 1)
        with pytest.raises(ValueError, match="source arena is stale"):
            source.next_block(1, 1)
    assert ledger.nodes == ledger.entries == 0


def test_ordered_block_accepts_append_without_invalidating_existing_ids() -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger) as source:
        block = source.next_block(1, 1)
        arenas = cast(
            tuple[LedgerSLPArena, LedgerSLPArena],
            object.__getattribute__(source, "_arenas"),
        )
        arena = arenas[cast(int, object.__getattribute__(source, "_active"))]
        arena.terminal(9)
        assert block.product == literal_action("5")
        assert source.next_block(1, 2).product == literal_action("25")
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("spatial", [False, True])
@pytest.mark.parametrize("shared", [False, True])
def test_segments_preserve_order_and_source_authentication(
    spatial: bool, shared: bool
) -> None:
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5OrderedBlockSource(ledger, spatial=spatial, shared_cache=shared) as source:
        block = source.next_block(8, 10_000)
        word = "".join(str(5**exponent) for exponent in range(1, 9))[
            : block.coefficient_count
        ]
        _assert_all_segments(block, word)
        source.next_block(1, 10)
        with pytest.raises(ValueError, match="stale or foreign"):
            block.segment(0, 0)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("shared", [False, True])
def test_bypass_rebuilds_only_the_requested_block_actions(shared: bool) -> None:
    ledger = ResourceLedger()
    with patch(
        "number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks.fold_slp_dag",
        wraps=fold_slp_dag,
    ) as compile_word:
        with Pow5OrderedBlockSource(ledger, shared_cache=shared) as source:
            block = source.next_block(4, 100)
            assert compile_word.call_count == 1
            assert block.prefix(3) == literal_action("525")
            assert block.prefix(3) == literal_action("525")
            assert compile_word.call_count == (1 if shared else 3)
    assert ledger.nodes == ledger.entries == 0


def test_failed_block_admission_preserves_previous_authority() -> None:
    ledger = ResourceLedger(max_nodes=1_000)
    with Pow5OrderedBlockSource(ledger) as source:
        old = source.next_block(1, 1)
        with pytest.raises(BlockContextBudgetExceeded):
            source.next_block(64, 100_000)
        assert old.product == Matrix2.digit(6)
        following = source.next_block(1, 2)
        assert following.product == literal_action("25")
    assert ledger.nodes == ledger.entries == 0


def test_bounded_source_reuses_owner_slots_across_blocks() -> None:
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5OrderedBlockSource(ledger) as source:
        owners = ledger.owner_count
        for _ in range(50):
            block = source.next_block(4, 20)
            assert 0 < block.coefficient_count <= 20
        assert ledger.owner_count == owners
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("exception_type", [RuntimeError, KeyboardInterrupt])
def test_failed_arena_retirement_revokes_block_and_allows_cleanup_retry(
    monkeypatch: pytest.MonkeyPatch, exception_type: type[BaseException]
) -> None:
    ledger = ResourceLedger()
    source = Pow5OrderedBlockSource(ledger)
    block = source.next_block(2, 20)
    original = LedgerSLPArena.rollback_unpublished_suffix
    failed = False

    def interrupted(arena: LedgerSLPArena, first_new_node: int) -> None:
        nonlocal failed
        if not failed:
            failed = True
            raise exception_type("injected source retirement failure")
        original(arena, first_new_node)

    monkeypatch.setattr(LedgerSLPArena, "rollback_unpublished_suffix", interrupted)
    with pytest.raises(exception_type, match="retirement failure"):
        source.next_block(2, 20)
    with pytest.raises(RuntimeError, match="closed"):
        _ = block.product
    source.close()
    assert ledger.nodes == ledger.entries == 0


def test_failed_construction_rollback_revokes_and_allows_cleanup_retry(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    source = Pow5OrderedBlockSource(ledger)
    block = source.next_block(2, 20)

    def fail_multiply(_left: Matrix2, _right: Matrix2) -> Matrix2:
        raise ValueError("injected construction failure")

    def fail_rollback(_arena: LedgerSLPArena, _first_new_node: int) -> None:
        raise RuntimeError("injected rollback failure")

    monkeypatch.setattr(Matrix2, "multiply", fail_multiply)
    monkeypatch.setattr(LedgerSLPArena, "rollback_unpublished_suffix", fail_rollback)
    with pytest.raises(RuntimeError, match="rollback failure"):
        source.next_block(2, 20)
    with pytest.raises(RuntimeError, match="closed"):
        _ = block.product
    source.close()
    assert ledger.nodes == ledger.entries == 0


def test_failed_candidate_reservation_close_is_retained_for_retry(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    source = Pow5OrderedBlockSource(ledger)
    block = source.next_block(2, 20)
    original = LedgerReservation.close
    failed = False

    def fail_multiply(_left: Matrix2, _right: Matrix2) -> Matrix2:
        raise ValueError("injected construction failure")

    def interrupted(reservation: LedgerReservation) -> None:
        nonlocal failed
        if not failed:
            failed = True
            raise RuntimeError("injected reservation close failure")
        original(reservation)

    monkeypatch.setattr(Matrix2, "multiply", fail_multiply)
    monkeypatch.setattr(LedgerReservation, "close", interrupted)
    with pytest.raises(RuntimeError, match="reservation close failure"):
        source.next_block(2, 20)
    with pytest.raises(RuntimeError, match="closed"):
        _ = block.product
    source.close()
    assert ledger.nodes == ledger.entries == 0


def test_settled_spatial_prefix_bypasses_trace_and_keeps_exact_clips(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("settled prefix must not discover spatial rows")

    monkeypatch.setattr(Pow5SpatialTrace, "issue", forbidden)
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        word = "5251256253125"
        cursor = 0
        for limit in (1, 2, 1, 2, 1, 2, 4):
            block = source.next_block(4, limit)
            count = block.coefficient_count
            assert block.product == literal_action(word[cursor : cursor + count])
            for i in range(count + 1):
                assert block.prefix(i) == literal_action(word[cursor : cursor + i])
            cursor += count
        assert cursor == len(word)
    assert ledger.nodes == ledger.entries == 0


def test_settled_spatial_rejects_changed_cursor_and_foreign_tile() -> None:
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        block = source.next_block(1, 1)
        tile = object.__getattribute__(source, "_tile")
        object.__setattr__(source, "_tile", None)
        with pytest.raises(ValueError, match="source binding changed"):
            _ = block.product
        object.__setattr__(source, "_tile", tile)
        value = object.__getattribute__(source, "_value")
        assert type(value) is int
        object.__setattr__(source, "_value", value + 1)
        with pytest.raises(ValueError, match="source cursor binding changed"):
            source.next_block(1, 1)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("exponent", [9, 48])
def test_spatial_byte_fallback_seals_the_word_and_successor(
    monkeypatch: pytest.MonkeyPatch, exponent: int
) -> None:
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        for _ in range(exponent - 1):
            source.next_block(1, 40)
        block = source.next_block(1, 40)
        row = str(5**exponent)
        assert isinstance(object.__getattribute__(source, "_word"), bytes)
        assert block.product == literal_action(row)
        with monkeypatch.context() as changed:
            changed.setattr(source, "_word", bytes(len(row)))
            with pytest.raises(ValueError, match="word source binding changed"):
                block.segment(1, 1)
        product = block.product
        entries = product.entries
        object.__setattr__(product, "entries", (1, 0, 0, 1))
        try:
            with pytest.raises(ValueError, match="word source binding changed"):
                _ = block.product
        finally:
            object.__setattr__(product, "entries", entries)
        monkeypatch.setattr(source, "_exponent", exponent + 1)
        with pytest.raises(ValueError, match="word source binding changed"):
            source.next_block(1, 40)
        monkeypatch.setattr(source, "_exponent", exponent)
        assert source.next_block(1, 40).product == literal_action(
            str(5 ** (exponent + 1))
        )
    assert ledger.nodes == ledger.entries == 0


def test_spatial_ordered_block_uses_only_open_head_and_guarded_suffix(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.antihydra import mahler_cf_packed_segment as packed

    reads: list[int] = []

    def count(digits: bytes, entries: MatrixEntries) -> MatrixEntries:
        reads.append(len(digits))
        return append_decimal_digits(digits, entries)

    monkeypatch.setattr(packed, "append_decimal_digits", count)
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        for _ in range(25):
            source.next_block(1, 40)
        row = str(5**26)
        block = source.next_block(1, 40)
        assert block.product == literal_action(row)
        assert reads == [len(row) - 6]
        reads.clear()
        _assert_all_segments(block, row, first=len(row) - 6)
        assert reads == []
        object.__setattr__(source, "_exponent", 27)
        with pytest.raises(ValueError, match="source binding changed"):
            _ = block.product
    assert ledger.nodes == ledger.entries == 0


def test_settled_six_column_cursor_packs_only_on_exact_handoff(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []
    spatial_widths: list[int] = []
    issue = Pow5SpatialTrace.issue

    def pack(value: int) -> int:
        calls.append(value)
        return sum(int(digit) << (24 * i) for i, digit in enumerate(str(value)[::-1]))

    def watch(
        trace: Pow5SpatialTrace, source: int, width: int, span: int
    ) -> tuple[tuple[int, int], ...]:
        spatial_widths.append(width)
        return issue(trace, source, width, span)

    monkeypatch.setattr(
        "number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks._pack_settled_decimal",
        pack,
    )
    monkeypatch.setattr(Pow5SpatialTrace, "issue", watch)
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        for exponent in range(1, 9):
            for digit in str(5**exponent):
                assert source.next_block(4, 1).product == literal_action(digit)
            assert calls == ([5**8] if exponent == 8 else [])
        assert spatial_widths == []
        block = source.next_block(1, 20)
        assert block.product == literal_action(str(5**9))
        assert spatial_widths == [6]
        assert calls == [5**8]
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("width", (7, 12, 16, 17))
@pytest.mark.parametrize("exponent", (28, 30, 31, 32))
def test_deferred_suffix_full_product_uses_only_its_authenticated_action(
    width: int, exponent: int
) -> None:
    from number_compiler.sequences.antihydra import (
        mahler_cf_low_period as low,
    )
    from number_compiler.sequences.antihydra import (
        mahler_cf_reciprocal_tile as tile_owner,
    )

    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True, shared_cache=False) as source:
        for _ in range(exponent - 1):
            source.next_block(1, 100)
        row = str(5**exponent)
        source.next_block(1, len(row) - width)
        block = source.next_block(1, width, prefix_limit=1)
        with (
            patch.object(
                low, "low_interval_response", wraps=low.low_interval_response
            ) as action,
            patch.object(
                tile_owner,
                "reciprocal_row_interval",
                wraps=tile_owner.reciprocal_row_interval,
            ) as fallback,
        ):
            assert block.product == literal_action(row[-width:])
            assert block.segment(0, width) == literal_action(row[-width:])
            if width <= 16:
                assert action.call_count == 2
                assert all(
                    call.args == (exponent, width, 0) for call in action.call_args_list
                )
                assert fallback.call_count == 0
            else:
                assert action.call_count == 0
                assert fallback.call_count > 0
            with pytest.raises(ValueError, match="stale or foreign"):
                _ = replace(block, _epoch=-1).product
        source.next_block(1, 100)
        with pytest.raises(ValueError, match="stale or foreign"):
            _ = block.product
    assert ledger.nodes == ledger.entries == 0


def test_deferred_suffix_product_keeps_funded_tile_fallback() -> None:
    from number_compiler.arithmetic.fields import dyadic_unit_phase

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
