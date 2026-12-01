"""Exact full power-of-five rows from the ordered source."""

import sys
from decimal import Decimal

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.ordered_matrix import Matrix2
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_cf_reciprocal_tile import ReciprocalTile
from number_compiler.sequences.antihydra.mahler_pow5_digit_receiver import (
    pow5_row_digits,
)
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlockSource,
)


@pytest.mark.parametrize("exponent", [0, 1, 2, 10, 23, 40, 120])
def test_direct_rows_match_integer_reference(exponent: int) -> None:
    value = 5**exponent
    assert pow5_row_digits(exponent, max_bits=value.bit_length()) == str(value).encode()
    if exponent:
        with pytest.raises(ValueError, match="max-output-bits"):
            pow5_row_digits(exponent, max_bits=value.bit_length() - 1)


def test_cached_source_row_is_authenticated_and_never_constructs_matrix(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbid(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("digit-only request constructed a continuant")

    monkeypatch.setattr(ReciprocalTile, "segment", forbid)
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        expected = b"1220703125"
        first = source.row_digits(13, max_bits=40)
        assert first == expected
        before = dict(ledger.counters)
        assert source.row_digits(13, max_bits=40) is first
        assert ledger.counters["mahler_cf_direct_row_issuances"] == 1
        assert ledger.counters["mahler_cf_direct_row_tile_hits"] == 1
        assert sum(ledger.counters.values()) == sum(before.values()) + 1
        with pytest.raises(ValueError, match="max-output-bits"):
            source.row_digits(13, max_bits=8)
        assert source.row_digits(14, max_bits=40) == b"6103515625"
        object.__setattr__(source, "_tile", None)
        with pytest.raises(ValueError, match="binding changed"):
            source.row_digits(14, max_bits=40)
    assert ledger.nodes == ledger.entries == 0


def test_whole_row_refuses_a_missing_tile_binding() -> None:
    with Pow5OrderedBlockSource(ResourceLedger(), reciprocal=True) as source:
        assert source.row_digits(3, max_bits=7) == b"125"
        object.__setattr__(source, "_tile_binding", None)
        with pytest.raises(ValueError, match="binding changed"):
            source.row_digits(3, max_bits=7)


def test_maximum_source_exponent_ignores_python_integer_string_limit() -> None:
    value = 5**4096
    expected = format(Decimal(value), "f").encode("ascii")
    previous = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(640)
        assert pow5_row_digits(4096, max_bits=value.bit_length()) == expected
    finally:
        sys.set_int_max_str_digits(previous)


def test_direct_row_can_continue_in_existing_ordered_source() -> None:
    with Pow5OrderedBlockSource(ResourceLedger(), reciprocal=True) as source:
        assert source.row_digits(3, max_bits=7) == b"125"
        block = source.next_block(1, 3)
        assert block.coefficient_count == 3
        assert block.product == literal_product("625")


@pytest.mark.parametrize("prefix_limit", (None, 1))
def test_existing_cf_tile_supplies_digits_and_reuses_them(
    monkeypatch: pytest.MonkeyPatch,
    prefix_limit: int | None,
) -> None:
    def forbid(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("a whole source tile should not descend or multiply")

    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.next_block(1, 1)
        block = source.next_block(1, 3, prefix_limit=prefix_limit)
        monkeypatch.setattr(ReciprocalTile, "segment", forbid)
        first = source.row_digits(2, max_bits=5)
        assert first == b"25"
        assert source.row_digits(2, max_bits=5) is first
        assert block.coefficient_count == 2
        assert ledger.counters.get("mahler_cf_direct_row_issuances", 0) == 0
        assert ledger.counters["mahler_cf_direct_row_source_reads"] == 1
        assert ledger.counters["mahler_cf_direct_row_tile_hits"] == 2
    assert ledger.nodes == ledger.entries == 0


def literal_product(digits: str) -> Matrix2:
    matrix = Matrix2.identity()
    for digit in digits:
        matrix = matrix.multiply(Matrix2.digit(int(digit) + 1))
    return matrix


def test_source_limit_and_budget_are_checked() -> None:
    ledger = ResourceLedger(max_nodes=0)
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        with pytest.raises(ValueError, match="exponent"):
            source.row_digits(4097, max_bits=10000)
        with pytest.raises(BlockContextBudgetExceeded, match="node budget"):
            source.row_digits(10, max_bits=100)
    assert ledger.nodes == ledger.entries == 0


def test_direct_helper_exposes_issuance_on_supplied_ledger() -> None:
    ledger = ResourceLedger()
    assert pow5_row_digits(13, max_bits=40, ledger=ledger) == b"1220703125"
    assert ledger.counters["mahler_cf_direct_row_issuances"] == 1
    assert ledger.counters.get("mahler_cf_direct_row_tile_hits", 0) == 0
    assert ledger.nodes == ledger.entries == 0
    with pytest.raises(BlockContextBudgetExceeded):
        pow5_row_digits(13, max_bits=40, ledger=ResourceLedger(max_nodes=0))
