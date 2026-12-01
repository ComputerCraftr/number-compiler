"""Authenticated compressed Entry cuts and exact signed decimal bands."""

from dataclasses import replace
from fractions import Fraction
from random import Random
from unittest.mock import patch

import pytest

from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.sequences.comma.cycle_entry_readout import (
    CycleEntryCut,
    ScaledEntryOffset,
    _at_most_scale,
)
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease


def ignore(_: int) -> None:
    pass


def test_scaled_comparison_matches_independent_integers() -> None:
    rng = Random(22328)
    for _ in range(4000):
        coefficient = rng.randrange(40)
        exponent = rng.randrange(40)
        ceiling = rng.randrange(40)
        collar = rng.randrange(-1000, 1000)
        actual = _at_most_scale(coefficient, exponent, collar, ceiling, ignore)
        expected = coefficient * 10**exponent + collar <= 10**ceiling
        assert actual == expected


def test_compressed_entry_matches_normal_absolute_queries() -> None:
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        assert owner._lease is not None
        cut = owner._lease.cycle_entry_cut(
            2,
            ScaledEntryOffset(3, 50, -7),
            charge_work=owner._charge,
            charge_bits=owner._charge_bits,
        )
        assert cut is not None and cut.cycle_scale is not None
        assert cut.cycle_constant is not None
        base = cut.base_clock
        origin = Fraction(
            base.numerator_scale * 10**929 + base.numerator_offset,
            base.denominator,
        )
        for cycles in range(3):
            if cycles:
                origin += (
                    cut.cycle_scale * 10 ** (929 + 924 * cycles) + cut.cycle_constant
                )
            assert origin.denominator == 1
            expected_owner = RankFreeCommaTerm(
                int(origin) + 3 * 10**50 - 7, shared_cache=False
            )
            selected = owner._lease.cycle_entry_cut(
                cycles,
                ScaledEntryOffset(3, 50, -7),
                charge_work=ignore,
                charge_bits=ignore,
            )
            assert selected is not None
            try:
                for position in (
                    0,
                    8,
                    48,
                    50,
                    51,
                    60,
                    selected.exponent - 1,
                    selected.exponent,
                    selected.exponent + 1,
                ):
                    expected = expected_owner.read_digit_band(position, 16)
                    assert (
                        selected.word(
                            position, 16, charge_work=ignore, charge_bits=ignore
                        )
                        == expected
                    )
            finally:
                expected_owner.close()
    finally:
        owner.close()


def test_astronomical_offset_mutation_and_revocation() -> None:
    owner = RankFreeCommaTerm(1)
    try:
        owner.require_certified_public_prefix()
        assert owner._lease is not None
        cycles, offset_power = 10**120, 10**119
        with (
            patch.object(
                RankFreeCommaTerm, "resolve_index", side_effect=AssertionError
            ),
            patch.object(SourceCycleLease, "nth", side_effect=AssertionError),
        ):
            cut = owner._lease.cycle_entry_cut(
                cycles,
                ScaledEntryOffset(3, offset_power, -7),
                charge_work=owner._charge,
                charge_bits=owner._charge_bits,
            )
            assert cut is not None
            assert cut.exponent == 929 + 924 * cycles
            # A small surrogate has the same low, collar and interior bands.
            surrogate = 138 * 10**1000 - 334
            for relative in (-99, -5, 0, 1, 5):
                got = cut.word(
                    offset_power + relative,
                    16,
                    charge_work=ignore,
                    charge_bits=ignore,
                )
                start = 1000 + relative
                expected = tuple(
                    int(d) for d in str(surrogate)[::-1][start : start + 16]
                )
                expected += (0,) * (16 - len(expected))
                assert got == expected
            assert owner._value is None
        with pytest.raises(PermissionError, match="issued by its source"):
            CycleEntryCut(
                cut.lease,
                cut.cycles,
                cut.offset,
                cut.base_clock,
                cut.cycle_scale,
                cut.cycle_constant,
                cut.sector,
                cut.exponent,
                cut.multiplier,
                cut.beta,
                object(),
            )
        with pytest.raises(PermissionError, match="different coordinates"):
            replace(cut, beta=cut.beta + 1)
        foreign_owner = RankFreeCommaTerm(1)
        try:
            foreign_owner.require_certified_public_prefix()
            with pytest.raises(PermissionError, match="issued by its source"):
                replace(cut, lease=foreign_owner._lease)
        finally:
            foreign_owner.close()
        object.__setattr__(cut.offset, "collar", -8)
        with pytest.raises(PermissionError, match="source binding"):
            cut.word(0, 16, charge_work=ignore, charge_bits=ignore)
        object.__setattr__(cut.offset, "collar", -7)
        clear_process_cache()
        with pytest.raises(PermissionError):
            cut.word(0, 16, charge_work=ignore, charge_bits=ignore)
    finally:
        owner.close()


def test_entry_cut_refuses_invalid_or_outside_source_guard() -> None:
    with pytest.raises(ValueError):
        ScaledEntryOffset(1, 0, -2)
    with pytest.raises(ValueError):
        ScaledEntryOffset(1 << 129, 0, 0)
    with pytest.raises(ValueError):
        ScaledEntryOffset(1, 1 << 4096, 0)
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        assert owner._lease is not None
        assert (
            owner._lease.cycle_entry_cut(
                0,
                ScaledEntryOffset(1, 929, 0),
                charge_work=owner._charge,
                charge_bits=owner._charge_bits,
            )
            is None
        )
    finally:
        owner.close()
