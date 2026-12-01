"""Authenticated compressed Entry cuts and exact signed decimal bands."""

from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from random import Random
from unittest.mock import patch

import pytest

from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.resources.temporal_diagnostic_records import TemporalCommaWork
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
        assert cut is not None
        clock = cut.clock_receipt(
            charge_work=owner._charge, charge_bits=owner._charge_bits
        )
        assert len(clock) == 5
        base, _, _, scale, constant = clock
        origin = Fraction(
            base.numerator_scale * 10**929 + base.numerator_offset,
            base.denominator,
        )
        for cycles in range(3):
            if cycles:
                origin += scale * 10 ** (929 + 924 * cycles) + constant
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
        assert owner.ledger.counters.get("comma_index_cycle_decodes", 0) == 0
        assert owner.ledger.counters.get("comma_index_round_decodes", 0) == 0
        assert owner.ledger.counters.get("comma_source_clock_cache_hits", 0) == 0
    finally:
        owner.close()


def test_source_clock_cache_reuses_only_matching_revision_and_lease(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(
        "number_compiler.sequences.comma.cycle_entry_readout._checked_scoped_entry_release",
        lambda *_args, **_kwargs: False,
    )
    clear_process_cache()
    first = RankFreeCommaTerm(1)
    try:
        first.require_certified_public_prefix()
        assert first._lease is not None
        cold = first._lease.cycle_entry_cut(
            1,
            ScaledEntryOffset(3, 50, -7),
            charge_work=first._charge,
            charge_bits=first._charge_bits,
        )
        assert cold is not None
        expected = cold.word(50, 16, charge_work=ignore, charge_bits=ignore)
        assert first.ledger.counters.get("comma_source_clock_cache_hits", 0) == 0
        anchor = first._lease.cycle_entry_cut(
            0,
            ScaledEntryOffset(3, 50, -7),
            charge_work=first._charge,
            charge_bits=first._charge_bits,
        )
        assert anchor is not None
        base = anchor.base_clock
        origin = Fraction(
            base.numerator_scale * 10**929 + base.numerator_offset, base.denominator
        )
        assert origin.denominator == 1
        index = int(origin) + 3 * 10**50 - 7
    finally:
        first.close()

    second = RankFreeCommaTerm(1)
    try:
        second.require_certified_public_prefix()
        assert second._lease is not None
        with patch(
            "number_compiler.sequences.comma.source_clock_cache._fold",
            side_effect=AssertionError("cached clock refolded source actions"),
        ):
            warm = second._lease.cycle_entry_cut(
                2,
                ScaledEntryOffset(3, 50, -7),
                charge_work=second._charge,
                charge_bits=second._charge_bits,
            )
            rational = second._lease.rational_cut(
                index, charge_work=second._charge, charge_bits=second._charge_bits
            )
        assert warm is not None
        assert warm.word(50, 16, charge_work=ignore, charge_bits=ignore) == expected
        assert rational is not None
        assert second.ledger.counters["comma_source_clock_cache_hits"] == 2
        assert (
            TemporalCommaWork.from_counters(
                second.ledger.counters
            ).source_clock_cache_hits
            == 2
        )
        assert second.ledger.counters.get("comma_index_round_decodes", 0) == 0
        assert second.ledger.counters.get("comma_writer_completions", 0) == 0
        assert second._value is None
        assert (
            second._lease.cycle_entry_cut(
                0,
                ScaledEntryOffset(1, 929, 0),
                charge_work=second._charge,
                charge_bits=second._charge_bits,
            )
            is None
        )
        assert second.ledger.counters["comma_source_clock_cache_hits"] == 2
        clear_process_cache()
        with pytest.raises(PermissionError, match="stale"):
            warm.word(50, 16, charge_work=ignore, charge_bits=ignore)
    finally:
        second.close()

    third = RankFreeCommaTerm(1)
    try:
        third.require_certified_public_prefix()
        assert third._lease is not None
        source = third._lease._store._require(third._lease)
        assert (
            third._lease.cycle_entry_cut(
                1,
                ScaledEntryOffset(3, 50, -7),
                charge_work=third._charge,
                charge_bits=third._charge_bits,
            )
            is not None
        )
        new_asset = tmp_path / "source-cycle.json"
        new_asset.write_bytes(source._asset.read_bytes())
        source._asset = new_asset
        with patch(
            "number_compiler.sequences.comma.source_clock_cache._fold",
            side_effect=AssertionError("file revision requires a fresh source fold"),
        ):
            with pytest.raises(AssertionError, match="file revision"):
                third._lease.cycle_entry_cut(
                    1,
                    ScaledEntryOffset(3, 50, -7),
                    charge_work=third._charge,
                    charge_bits=third._charge_bits,
                )
    finally:
        third.close()


def test_scoped_entry_candidate_loads_five_blocks_and_defers_clock() -> None:
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        assert owner._lease is not None
        with (
            patch(
                "number_compiler.sequences.comma.cycle_entry_readout._checked_scoped_entry_release",
                return_value=True,
            ),
            patch(
                "number_compiler.sequences.comma.source_clock_cache._fold",
                side_effect=AssertionError("admission evaluated the absolute clock"),
            ),
        ):
            cut = owner._lease.cycle_entry_cut(
                1,
                ScaledEntryOffset(3, 50, -7),
                charge_work=owner._charge,
                charge_bits=owner._charge_bits,
            )
        assert cut is not None and cut.base_clock is None
        assert owner.ledger.counters["comma_index_round_decodes"] == 5
        assert owner.ledger.counters.get("comma_writer_completions", 0) == 0
        assert owner.ledger.counters["comma_work"] < 10_000
        clock = cut.clock_receipt(
            charge_work=owner._charge, charge_bits=owner._charge_bits
        )
        assert len(clock) == 5
        origin, exponent, sector, scale, constant = clock
        assert (exponent, sector) == (929, cut.sector)
        first = Fraction(
            origin.numerator_scale * 10**929 + origin.numerator_offset,
            origin.denominator,
        )
        index = first + scale * 10**1853 + constant + 3 * 10**50 - 7
        assert index.denominator == 1
        reference = RankFreeCommaTerm(int(index), shared_cache=False)
        try:
            for start in (0, 49, 50, 60, 1852, 1853):
                assert cut.word(
                    start, 16, charge_work=ignore, charge_bits=ignore
                ) == reference.read_digit_band(start, 16)
        finally:
            reference.close()
    finally:
        owner.close()


def test_scoped_entry_candidate_rejects_missing_crossing() -> None:
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        assert owner._lease is not None
        source = owner._lease._store._require(owner._lease)
        with (
            patch(
                "number_compiler.sequences.comma.cycle_entry_readout._checked_scoped_entry_release",
                return_value=True,
            ),
            patch.object(source, "_rounds_for", return_value=iter(())),
            pytest.raises(PermissionError, match="incomplete"),
        ):
            owner._lease.cycle_entry_cut(
                0,
                ScaledEntryOffset(0, 0, 0),
                charge_work=owner._charge,
                charge_bits=owner._charge_bits,
            )
    finally:
        owner.close()
