"""Authenticated compressed Entry cuts and exact signed decimal bands."""

from copy import copy
from dataclasses import replace
from fractions import Fraction
from importlib.resources.abc import Traversable
from pathlib import Path
from random import Random
from unittest.mock import patch

import pytest

from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.resources.temporal_diagnostic_records import TemporalCommaWork
from number_compiler.sequences.comma.cycle_entry_readout import (
    ScaledEntryOffset,
    at_most_decimal_scale,
)
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease
from tests.sequences.comma.support.entry_access import admitted_entry
from tests.sequences.comma.support.powered_index_cases import clock_origin
from tests.support.private_attributes import private_test_attribute


def ignore(_: int) -> None:
    pass


def test_scaled_comparison_matches_independent_integers() -> None:
    rng = Random(22328)
    for _ in range(4000):
        coefficient = rng.randrange(40)
        exponent = rng.randrange(40)
        ceiling = rng.randrange(40)
        collar = rng.randrange(-1000, 1000)
        actual = at_most_decimal_scale(coefficient, exponent, collar, ceiling, ignore)
        expected = coefficient * 10**exponent + collar <= 10**ceiling
        assert actual == expected


def test_compressed_entry_matches_normal_absolute_queries() -> None:
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        owner_lease, charge_work, charge_bits = admitted_entry(owner)
        cut = owner_lease.cycle_entry_cut(
            2,
            ScaledEntryOffset(3, 50, -7),
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        assert cut is not None
        origin, scale, constant = clock_origin(cut, charge_work, charge_bits)
        for cycles in range(3):
            if cycles:
                origin += scale * 10 ** (929 + 924 * cycles) + constant
            assert origin.denominator == 1
            expected_owner = RankFreeCommaTerm(
                int(origin) + 3 * 10**50 - 7, shared_cache=False
            )
            selected = owner_lease.cycle_entry_cut(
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
        owner_lease, charge_work, charge_bits = admitted_entry(owner)
        cycles, offset_power = 10**120, 10**119
        with (
            patch.object(
                RankFreeCommaTerm, "resolve_index", side_effect=AssertionError
            ),
            patch.object(SourceCycleLease, "nth", side_effect=AssertionError),
        ):
            cut = owner_lease.cycle_entry_cut(
                cycles,
                ScaledEntryOffset(3, offset_power, -7),
                charge_work=charge_work,
                charge_bits=charge_bits,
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
            assert private_test_attribute(owner, "_value") is None
        with pytest.raises(PermissionError, match="issued by its source"):
            untrusted = copy(cut)
            object.__setattr__(untrusted, "_issuer", object())
            replace(untrusted)
        with pytest.raises(PermissionError, match="different coordinates"):
            replace(cut, beta=cut.beta + 1)
        foreign_owner = RankFreeCommaTerm(1)
        try:
            foreign_lease, _, _ = admitted_entry(foreign_owner)
            with pytest.raises(PermissionError, match="issued by its source"):
                replace(cut, lease=foreign_lease)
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
        owner_lease, charge_work, charge_bits = admitted_entry(owner)
        assert (
            owner_lease.cycle_entry_cut(
                0,
                ScaledEntryOffset(1, 929, 0),
                charge_work=charge_work,
                charge_bits=charge_bits,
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
    def unavailable(*_args: object, **_kwargs: object) -> bool:
        return False

    monkeypatch.setattr(
        "number_compiler.sequences.comma.cycle_entry_readout._checked_scoped_entry_release",
        unavailable,
    )
    clear_process_cache()
    first = RankFreeCommaTerm(1)
    try:
        first_lease, charge_work, charge_bits = admitted_entry(first)
        cold = first_lease.cycle_entry_cut(
            1,
            ScaledEntryOffset(3, 50, -7),
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        assert cold is not None
        expected = cold.word(50, 16, charge_work=ignore, charge_bits=ignore)
        assert first.ledger.counters.get("comma_source_clock_cache_hits", 0) == 0
        anchor = first_lease.cycle_entry_cut(
            0,
            ScaledEntryOffset(3, 50, -7),
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        assert anchor is not None
        base = anchor.base_clock
        assert base is not None
        origin = Fraction(
            base.numerator_scale * 10**929 + base.numerator_offset, base.denominator
        )
        assert origin.denominator == 1
        index = int(origin) + 3 * 10**50 - 7
    finally:
        first.close()

    second = RankFreeCommaTerm(1)
    try:
        second_lease, charge_work, charge_bits = admitted_entry(second)
        with patch(
            "number_compiler.sequences.comma.source_clock_cache._fold",
            side_effect=AssertionError("cached clock refolded source actions"),
        ):
            warm = second_lease.cycle_entry_cut(
                2,
                ScaledEntryOffset(3, 50, -7),
                charge_work=charge_work,
                charge_bits=charge_bits,
            )
            rational = second_lease.rational_cut(
                index, charge_work=charge_work, charge_bits=charge_bits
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
        assert private_test_attribute(second, "_value") is None
        assert (
            second_lease.cycle_entry_cut(
                0,
                ScaledEntryOffset(1, 929, 0),
                charge_work=charge_work,
                charge_bits=charge_bits,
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
        third_lease, charge_work, charge_bits = admitted_entry(third)
        assert (
            third_lease.cycle_entry_cut(
                1,
                ScaledEntryOffset(3, 50, -7),
                charge_work=charge_work,
                charge_bits=charge_bits,
            )
            is not None
        )
        with third_lease.checked_index() as source:
            new_asset = tmp_path / "source-cycle.json"
            asset = private_test_attribute(source, "_asset")
            assert isinstance(asset, Traversable)
            new_asset.write_bytes(asset.read_bytes())
            with (
                patch.object(source, "_asset", new_asset),
                patch(
                    "number_compiler.sequences.comma.source_clock_cache._fold",
                    side_effect=AssertionError(
                        "file revision requires a fresh source fold"
                    ),
                ),
            ):
                with pytest.raises(AssertionError, match="file revision"):
                    third_lease.cycle_entry_cut(
                        1,
                        ScaledEntryOffset(3, 50, -7),
                        charge_work=charge_work,
                        charge_bits=charge_bits,
                    )
    finally:
        third.close()


def test_scoped_entry_candidate_loads_five_blocks_and_defers_clock() -> None:
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        owner_lease, charge_work, charge_bits = admitted_entry(owner)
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
            cut = owner_lease.cycle_entry_cut(
                1,
                ScaledEntryOffset(3, 50, -7),
                charge_work=charge_work,
                charge_bits=charge_bits,
            )
        assert cut is not None and cut.base_clock is None
        assert owner.ledger.counters["comma_index_round_decodes"] == 5
        assert owner.ledger.counters.get("comma_writer_completions", 0) == 0
        assert owner.ledger.counters["comma_work"] < 10_000
        clock = cut.clock_receipt(charge_work=charge_work, charge_bits=charge_bits)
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
        owner_lease, charge_work, charge_bits = admitted_entry(owner)
        with (
            owner_lease.checked_index() as source,
            patch(
                "number_compiler.sequences.comma.cycle_entry_readout._checked_scoped_entry_release",
                return_value=True,
            ),
            patch.object(source, "clock_rounds", return_value=iter(())),
            pytest.raises(PermissionError, match="incomplete"),
        ):
            owner_lease.cycle_entry_cut(
                0,
                ScaledEntryOffset(0, 0, 0),
                charge_work=charge_work,
                charge_bits=charge_bits,
            )
    finally:
        owner.close()


def test_relative_entry_clock_uses_one_issued_cycle_action() -> None:
    from fractions import Fraction

    from number_compiler.sequences.comma.cycle_entry_readout import (
        _relative_clock_from_actions,
    )
    from number_compiler.sequences.comma.weighted_index_locator import (
        ORIGIN_INDEX,
        ClockAction,
    )

    prefix = ClockAction(Fraction(2, 3), Fraction(7, 5), 919)
    cycle = ClockAction(Fraction(5, 7), Fraction(11, 3), 924)
    weight, scale, constant = _relative_clock_from_actions(
        prefix, cycle, charge_work=ignore, charge_bits=ignore
    )
    base = Fraction(
        weight.numerator_scale * 10**929 + weight.numerator_offset, weight.denominator
    )
    assert base == ORIGIN_INDEX + Fraction(2, 3) * 10**10 + Fraction(7, 5)
    following = base + scale * 10**1853 + constant
    assert following == (
        base
        + (Fraction(5, 7) + Fraction(2, 3) * (10**924 - 1)) * 10**10
        + Fraction(11, 3)
    )
    with pytest.raises(PermissionError, match="phase advance"):
        _relative_clock_from_actions(
            ClockAction(Fraction(1), Fraction(0), 918),
            cycle,
            charge_work=ignore,
            charge_bits=ignore,
        )


def test_powered_relative_entry_consumes_one_source_clock() -> None:
    """A licensed Entry projects the same cycle action as the independent fold."""
    from os import environ

    from tests.sequences.comma.support.powered_index_cases import issued_clock_origin

    legacy = RankFreeCommaTerm(1, shared_cache=False)
    try:
        with patch.dict(environ, {"NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "0"}):
            expected = issued_clock_origin(legacy, ignore)
    finally:
        legacy.close()

    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        lease, work, bits = admitted_entry(owner)
        with (
            patch.dict(environ, {"NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "1"}),
            patch(
                "number_compiler.sequences.comma.source_clock_cache._fold",
                side_effect=AssertionError("CRT Entry reopened the legacy clock fold"),
            ),
            patch(
                "number_compiler.sequences.comma.cycle_entry_readout._scoped_entry_sector",
                side_effect=AssertionError(
                    "CRT Entry reopened the legacy Entry rounds"
                ),
            ),
        ):
            cut = lease.cycle_entry_cut(
                2, ScaledEntryOffset(0, 0, 0), charge_work=work, charge_bits=bits
            )
            assert cut is not None and cut.base_clock is not None
            assert owner.ledger.counters["comma_index_round_decodes"] == 1
            actual = clock_origin(cut, work, bits)
        assert actual == expected
        assert owner.ledger.counters["comma_crt_projected_bindings"] > 0
        assert owner.ledger.counters.get("comma_writer_completions", 0) == 0
    finally:
        owner.close()
