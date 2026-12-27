"""Independent decimal and authority checks for the finite CF source."""

from dataclasses import replace
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.ordered_matrix import Matrix2
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_pow5_source import Pow5CFSource
from tests.support.private_attributes import (
    checked_integer_response,
    private_test_attribute,
)


def test_all_decimal_digits_and_carry_seams_match_literal_multiplication() -> None:
    ledger = ResourceLedger()
    with Pow5CFSource(ledger) as source:
        arena = private_test_attribute(source, "_arena")
        assert isinstance(arena, LedgerSLPArena)
        successor = private_test_attribute(source, "_pointed_successor")
        assert callable(successor)
        for digit in range(10):
            for inlet in range(5):
                # A lower digit with the requested outgoing carry supplies the
                # inlet to the next digit in physical multiplication order.
                root = arena.word((2 * inlet, digit))
                result, carry = checked_integer_response(successor(root), 2)
                value = 2 * inlet + 10 * digit
                expected = 5 * value
                assert list(arena.materialize(result)) == [
                    expected % 10,
                    (expected // 10) % 10,
                ]
                assert carry == expected // 100


def test_ordered_source_keeps_modulo_25_carry_and_interior_bits() -> None:
    with Pow5CFSource(ResourceLedger()) as source:
        rows: dict[int, tuple[int, ...]] = {}
        for exponent in range(1, 38):
            row = source.next_row()
            if exponent == 12:
                assert "".join(str(row.digit_at(i)) for i in range(1, 3)) == "44"
                entries = row.segment(1, 2).entries
                assert tuple(value % 5 for value in entries) == (1, 0, 0, 1)
                assert tuple(value % 25 for value in entries) == (1, 5, 5, 1)
            if exponent in (35, 37):
                word = tuple(
                    row.digit_at(index) for index in reversed(range(row.width))
                )
                cut = 15 if exponent == 35 else 10
                rows[exponent] = word[cut : cut + 8]
        assert rows[35] == (5, 4, 0, 3, 8, 3, 0, 1)
        assert rows[37] == (5, 2, 4, 3, 8, 1, 4, 1)
        assert tuple(d >= 5 for d in rows[35]) == tuple(d >= 5 for d in rows[37])
        assert tuple(d % 2 for d in rows[35]) == tuple(d % 2 for d in rows[37])
        assert rows[35] != rows[37]


def literal_matrix(digits: str) -> Matrix2:
    value = Matrix2.identity()
    for digit in digits:
        value = value.multiply(Matrix2.digit(int(digit) + 1))
    return value


@pytest.mark.parametrize("shared", [False, True])
def test_rows_and_ordered_intervals_match_integer_oracle(shared: bool) -> None:
    ledger = ResourceLedger()
    with Pow5CFSource(ledger, shared_cache=shared) as source:
        row = source.next_row()
        assert row.exponent == row.width == 1
        assert row.segment(0, 1) == Matrix2.digit(6)
        for exponent in range(2, 46):
            previous, row = row, source.next_row()
            expected = str(5**exponent)
            assert row.exponent == exponent
            assert row.width == len(expected)
            assert "".join(str(row.digit_at(i)) for i in range(row.width)) == expected
            for begin, end in (
                (0, row.width),
                (0, 1),
                (row.width - 1, row.width),
                (row.width // 3, row.width),
            ):
                assert row.segment(begin, end - begin) == literal_matrix(
                    expected[begin:end]
                )
            with pytest.raises(ValueError, match="stale or foreign"):
                _ = previous.width
    assert ledger.nodes == 0
    assert ledger.entries == 0
    with pytest.raises(RuntimeError, match="closed"):
        _ = row.width


def test_suffix_clock_does_not_walk_source_digits(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.antihydra import mahler_cf_low_period

    with Pow5CFSource(ResourceLedger()) as source:
        row = source.next_row()
        for _ in range(29):
            row = source.next_row()
        expected = str(5**30)

        def forbidden(*_args: object, **_kwargs: object) -> None:
            raise AssertionError("source subtree must not be folded")

        with patch.object(
            mahler_cf_low_period,
            "low_suffix_response",
            wraps=mahler_cf_low_period.low_suffix_response,
        ) as response:
            monkeypatch.setattr(source, "checked_segment", forbidden)
            for length in (1, 4, 5, 6, 7, 12, 16):
                assert row.segment(row.width - length, length) == literal_matrix(
                    expected[-length:]
                )
            assert [call.args[1] for call in response.call_args_list] == [
                1,
                4,
                5,
                6,
                7,
                12,
                16,
            ]
            with pytest.raises(ValueError, match="stale or foreign"):
                replace(row, _exponent=31).segment(row.width - 8, 8)
            assert response.call_count == 7
            source.ledger.tighten_limits(
                source.ledger.nodes, source.ledger.max_cache_entries
            )
            with pytest.raises(BlockContextBudgetExceeded):
                row.segment(row.width - 8, 8)
            assert response.call_count == 7


def test_long_suffix_keeps_authenticated_source_fold() -> None:
    with Pow5CFSource(ResourceLedger()) as source:
        row = source.next_row()
        for _ in range(29):
            row = source.next_row()
        with patch.object(
            source, "checked_segment", wraps=source.checked_segment
        ) as fold:
            assert row.segment(row.width - 17, 17) == literal_matrix(str(5**30)[-17:])
            assert fold.call_count == 1


def test_interior_clock_uses_authenticated_source_without_folding(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with Pow5CFSource(ResourceLedger()) as source:
        row = source.next_row()
        for _ in range(29):
            row = source.next_row()
        expected = str(5**30)

        def forbidden(*_args: object, **_kwargs: object) -> None:
            raise AssertionError("source subtree must not be folded")

        monkeypatch.setattr(source, "checked_segment", forbidden)
        for trailing, length in ((1, 2), (7, 4), (10, 6)):
            start = row.width - trailing - length
            assert row.segment(start, length) == literal_matrix(
                expected[start : start + length]
            )
        with pytest.raises(ValueError, match="stale or foreign"):
            replace(row, _exponent=31).segment(row.width - 3, 2)


def test_forged_row_and_out_of_bounds_are_rejected() -> None:
    with Pow5CFSource(ResourceLedger()) as source:
        row = source.next_row()
        for forged in (
            replace(row, _exponent=2),
            replace(row, _root=-1),
            replace(row, _epoch=0),
        ):
            with pytest.raises(ValueError, match="stale or foreign"):
                _ = forged.exponent
        for start, length in ((-1, 1), (0, 0), (0, 2)):
            with pytest.raises(ValueError, match="outside"):
                row.segment(start, length)
        with pytest.raises(ValueError, match="outside"):
            row.digit_at(row.width)


def test_foreign_owner_and_failed_row_publication_preserve_current_source() -> None:
    ledger = ResourceLedger()
    with Pow5CFSource(ledger) as source, Pow5CFSource(ResourceLedger()) as foreign:
        row = source.next_row()
        foreign.next_row()
        with pytest.raises(ValueError, match="stale or foreign"):
            _ = replace(row, _source=foreign).width
        retained = ledger.nodes
        ledger.tighten_limits(retained, ledger.max_cache_entries)
        with pytest.raises(BlockContextBudgetExceeded):
            source.next_row()
        assert row.exponent == 1
        assert row.digit_at(0) == 5
        assert ledger.nodes == retained
    assert ledger.nodes == ledger.entries == 0


def test_compaction_retires_prior_rows_and_bounds_ledger() -> None:
    ledger = ResourceLedger(max_nodes=10_000)
    with Pow5CFSource(ledger) as source:
        previous = source.next_row()
        for exponent in range(2, 201):
            row = source.next_row()
            if exponent % 25 == 0:
                assert "".join(str(row.digit_at(i)) for i in range(row.width)) == str(
                    5**exponent
                )
        with pytest.raises(ValueError, match="stale or foreign"):
            _ = previous.width
        assert ledger.peak_nodes < 10_000
    assert ledger.nodes == 0


def test_failed_compaction_revokes_and_cleans_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    source = Pow5CFSource(ledger)

    def fail() -> None:
        raise RuntimeError("injected compaction failure")

    monkeypatch.setattr(source, "_compact_current_root", fail)
    with pytest.raises(RuntimeError, match="injected compaction failure"):
        for _ in range(300):
            source.next_row()
    with pytest.raises(RuntimeError, match="closed"):
        source.next_row()
    assert ledger.nodes == 0


def test_settled_forward_suffixes_preserve_phase_and_zero_digits(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with Pow5CFSource(ResourceLedger()) as source:

        def forbidden(*_args: object, **_kwargs: object) -> None:
            raise AssertionError("settled suffix must not fold source")

        monkeypatch.setattr(source, "checked_segment", forbidden)
        for exponent in range(1, 41):
            row = source.next_row()
            literal = str(5**exponent)
            for length in (5, 6, 7, 12, 16):
                if length <= row.width and length <= exponent:
                    assert row.segment(row.width - length, length) == literal_matrix(
                        literal[-length:]
                    )
