"""Literal query-index cuts and delayed signed carry controls."""

from random import Random

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.comma.entry_decimal import grammar_locator_carry
from number_compiler.sequences.comma.literal_query_cut import literal_query_cut


def test_literal_cuts_match_independent_integer_arithmetic() -> None:
    rng = Random(4023)
    for _ in range(1500):
        index = rng.randrange(10**75)
        places = rng.randrange(100)
        count = rng.randrange(1, 17)
        denominator = rng.randrange(1, 100000)
        multiplier = rng.randrange(100)
        work: list[int] = []
        bits: list[int] = []
        cut = literal_query_cut(
            index,
            places,
            count,
            denominator,
            multiplier,
            max_operand_bits=3000,
            charge_work=work.append,
            charge_bits=bits.append,
        )
        assert cut is not None
        scale = 10**places
        high, low = divmod(index, scale)
        product = denominator * multiplier * low
        quotient, remainder = divmod(product, scale)
        assert cut.high == high % 10**count
        assert cut.compact_low() == (0, denominator * low)
        assert cut.quotient() == quotient
        for threshold in (0, 1, scale // 2, scale, scale + 1):
            assert cut.remainder_ge(threshold, False) == (remainder >= threshold)
            assert cut.remainder_ge(threshold, True) == (scale - remainder <= threshold)
        assert work and bits


def test_authenticated_literal_tie_asks_remainder_only_when_needed() -> None:
    work: list[int] = []
    cut = literal_query_cut(
        1,
        1,
        1,
        2,
        46,
        max_operand_bits=1000,
        charge_work=work.append,
        charge_bits=lambda _bits: None,
    )
    assert cut is not None
    observed: list[tuple[int, bool]] = []

    def remainder_ge(threshold: int, complement: bool) -> bool:
        observed.append((threshold, complement))
        return cut.remainder_ge(threshold, complement)

    carry = grammar_locator_carry(
        cut.quotient(),
        (0, 0),
        1,
        46,
        -6,
        2,
        remainder_ge,
        charge_work=work.append,
        charge_bits=lambda _bits: None,
    )
    assert carry == 4
    assert observed == [(2, False)]


def test_large_cut_skips_scale_and_operand_budget_fails_closed() -> None:
    cut = literal_query_cut(
        11,
        10**20,
        16,
        5,
        7,
        max_operand_bits=100,
        charge_work=lambda _work: None,
        charge_bits=lambda _bits: None,
    )
    assert cut is not None and cut.high == 0
    assert cut.quotient() == 0
    assert cut.remainder_ge(384, False) is True
    assert cut.remainder_ge(386, False) is False
    assert cut.remainder_ge(10**10, True) is False
    limited = literal_query_cut(
        1001,
        1,
        1,
        10**40,
        10**40,
        max_operand_bits=100,
        charge_work=lambda _work: None,
        charge_bits=lambda _bits: None,
    )
    assert limited is not None
    with pytest.raises(BlockContextBudgetExceeded):
        limited.compact_low()
    assert (
        literal_query_cut(
            10**40,
            1,
            1,
            2,
            3,
            max_operand_bits=100,
            charge_work=lambda _work: None,
            charge_bits=lambda _bits: None,
        )
        is None
    )


def test_carry_composes_with_random_index_and_entry_residues() -> None:
    rng = Random(8802)
    for _ in range(2500):
        places = rng.randrange(1, 32)
        scale = 10**places
        index = rng.randrange(1, 10**36)
        entry = rng.randrange(10**36)
        multiplier = rng.randrange(1, 100)
        denominator = rng.randrange(1, 5000)
        beta = rng.randrange(-(10**8), 10**8)
        cut = literal_query_cut(
            index,
            places,
            16,
            denominator,
            multiplier,
            max_operand_bits=3000,
            charge_work=lambda _work: None,
            charge_bits=lambda _bits: None,
        )
        assert cut is not None
        result = grammar_locator_carry(
            cut.quotient(),
            (0, denominator * (entry % scale)),
            places,
            multiplier,
            beta,
            denominator,
            cut.remainder_ge,
            charge_work=lambda _work: None,
            charge_bits=lambda _bits: None,
        )
        assert result == (multiplier * (index % scale - entry % scale) + beta) // scale
