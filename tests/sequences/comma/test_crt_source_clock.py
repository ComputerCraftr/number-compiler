"""Guarded CRT clock uses issued source geometry and bounded source receipts."""

from dataclasses import replace
from fractions import Fraction
from os import environ
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import LedgerReservation
from number_compiler.sequences.comma import crt_clock_observation, crt_selection
from number_compiler.sequences.comma.crt_graph_fork import graph_fork
from number_compiler.sequences.comma.crt_guard_arena import CRTGuardArena
from number_compiler.sequences.comma.crt_source_geometry import PackedSectorArcs
from number_compiler.sequences.comma.crt_weighted_clock import (
    CRTContraction,
    CRTWeightedClock,
    build_crt_weighted_clock,
    chart_order,
    guard_contains,
    phase_arcs,
)
from number_compiler.sequences.comma.cycle_entry_readout import ScaledEntryOffset
from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_initial_action import (
    INITIAL_SAFE_OFFSET,
    INITIAL_STOP_OFFSET,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_INDEX,
    LiteralIndexQuery,
    literal_cut,
    locate_source,
)
from tests.sequences.comma.support.powered_index_access import lease
from tests.sequences.comma.support.powered_index_cases import issued_clock_origin


def _ignore(_: int) -> None:
    pass


def test_checked_guard_union_preserves_correlated_residues() -> None:
    arena = CRTGuardArena(_ignore, _ignore, _ignore)
    lane_period = 4 * 3 * 7
    first = arena.scope(lane_period, 0)
    second = arena.scope(lane_period, 64)
    guarded = arena.union(first, second, overlap_error="overlapping guard")
    assert guard_contains(arena.nodes, guarded, 0)
    assert guard_contains(arena.nodes, guarded, 64)
    assert not guard_contains(arena.nodes, guarded, 28)

    broad = arena.scope(4, 0)
    assert arena.union(guarded, broad) == broad
    with pytest.raises(PermissionError, match="overlapping guard"):
        arena.union(guarded, broad, overlap_error="overlapping guard")


def test_graph_forks_match_every_checked_cycle_row() -> None:
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        with lease(owner).checked_index() as source:
            clock = source.weighted_clock(_ignore, _ignore, contracted_only=True)
            assert isinstance(clock, CRTWeightedClock)
            expected = source.clock_cycle(_ignore).rows
            assert (
                tuple(graph_fork(clock.data, i).row for i in range(len(expected)))
                == expected
            )
    finally:
        owner.close()


def test_terminal_arc_after_receiving_round_avoids_cycle_decoder(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    index = 198_701_660_613
    expected_owner = RankFreeCommaTerm(index, shared_cache=False)
    value_owner = RankFreeCommaTerm(index, shared_cache=False)
    clock_owner = RankFreeCommaTerm(index, shared_cache=False)
    try:
        with monkeypatch.context() as legacy:
            legacy.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "0")
            expected_value = expected_owner.materialize()
            expected_clock = expected_owner.clock()
        monkeypatch.delenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", raising=False)
        with (
            patch.object(
                IndexedSourceCycle,
                "clock_cycle",
                side_effect=AssertionError("selected fork decoded complete cycle"),
            ),
            patch(
                "number_compiler.sequences.comma.indexed_source_cycle."
                "source20_cycle_cut_from_blocks",
                side_effect=AssertionError("selected fork used legacy visitor"),
            ),
        ):
            assert value_owner.materialize() == expected_value
            assert clock_owner.clock() == expected_clock
        assert value_owner.ledger.counters.get("comma_index_cycle_decodes", 0) == 0
        assert clock_owner.ledger.counters.get("comma_index_cycle_decodes", 0) == 0
    finally:
        expected_owner.close()
        value_owner.close()
        clock_owner.close()


def test_guarded_clock_issues_one_source_and_reuses_projected_entry() -> None:
    owner = RankFreeCommaTerm(1, shared_cache=False)
    baseline = RankFreeCommaTerm(1, shared_cache=False)
    foreign = RankFreeCommaTerm(1, shared_cache=False)
    try:
        expected_origin, _, _ = issued_clock_origin(baseline, _ignore)
        owner.require_certified_public_prefix()
        foreign.require_certified_public_prefix()
        with (
            lease(owner).checked_index() as source,
            lease(foreign).checked_index() as other,
        ):
            with patch.dict(
                environ, {"NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "1"}
            ):
                with (
                    patch.object(
                        IndexedSourceCycle,
                        "clock_round",
                        side_effect=AssertionError("cold clock opened a round"),
                    ),
                    patch.object(
                        PackedSectorArcs,
                        "row_at",
                        side_effect=AssertionError(
                            "cold clock eagerly hydrated an arc"
                        ),
                    ),
                ):
                    clock = source.weighted_clock(_ignore, _ignore)
                assert isinstance(clock, CRTWeightedClock)
                assert source.ledger.counters.get("comma_index_round_decodes", 0) == 0
                assert clock.cycle_action.advance == 924
                prefix, sector = clock.project_entry(
                    source, 919, ("Entry", 1, 3), _ignore, _ignore
                )
                assert (
                    prefix.advance,
                    sector.leading,
                    sector.offset,
                    sector.phase,
                ) == (919, 1, 3, 5)
                origin = clock.origin(0, prefix.scale, prefix.constant)
                assert origin.d == clock.data.denominator < clock.denominator
                assert (
                    Fraction(origin.a * 10**origin.exponent + origin.c, origin.d)
                    == expected_origin
                )
                assert source.ledger.counters["comma_index_round_decodes"] == 1
                prefix_contraction = CRTContraction(clock.data, _ignore, _ignore)
                for start, stop in ((0, 4), (7, 1), (918, 924), (923, 924), (321, 321)):
                    with source.clock_workspace(nodes=24_576):
                        interval = prefix_contraction.between(start, stop)
                        before = prefix_contraction.prefix(start)
                        after = prefix_contraction.prefix(stop)
                    assert interval == (after[0] - before[0], after[1] - before[1])
                # Compare with literal guard membership, not a second cover
                # evaluator. The distinct projected residues share this oracle.
                literal_scale = Fraction(0)
                literal_constant = Fraction(0)
                for phase in range(25):
                    arcs = sorted(
                        (
                            arc
                            for arc, guard in clock.data.iter_arcs()
                            if guard_contains(clock.data.nodes, guard, phase)
                            and (
                                phase
                                or chart_order(arc.chart) >= chart_order(("Near", 1, 1))
                            )
                        ),
                        key=lambda arc: chart_order(arc.chart),
                    )
                    assert phase_arcs(clock.data, phase, _ignore) == arcs
                    literal_scale += (
                        sum((arc.scale for arc in arcs), Fraction(0)) * 10**phase
                    )
                    literal_constant += sum((arc.constant for arc in arcs), Fraction(0))
                    if phase in (0, 1, 10, 11, 24):
                        assert prefix_contraction.prefix(phase + 1) == (
                            literal_scale,
                            literal_constant,
                        )
                with (
                    patch.object(
                        crt_clock_observation,
                        "CRTContraction",
                        wraps=CRTContraction,
                    ) as contraction_factory,
                    patch.object(
                        crt_selection,
                        "CRTContraction",
                        side_effect=AssertionError("duplicate CRT contraction"),
                    ),
                ):
                    observation = clock.clock_at(source, ORIGIN_INDEX, _ignore, _ignore)
                assert contraction_factory.call_count == 1
                assert (
                    observation.value,
                    observation.cycles,
                    observation.prefix,
                    observation.seams,
                    observation.represented,
                ) == (19_999_999_999, 56_774_245, 197, 76, ORIGIN_INDEX - 1)
                assert (
                    source.ledger.counters.get("comma_crt_clock_observations", 0) == 0
                )
                selection = crt_selection.locate_crt_selection(
                    clock,
                    source,
                    LiteralIndexQuery(ORIGIN_INDEX, _ignore, _ignore),
                    _ignore,
                    _ignore,
                )
                selection.require_binding(clock, source)
                for forged in (
                    replace(selection, scale=selection.scale + 1),
                    replace(selection, phase_scale=selection.phase_scale + 1),
                ):
                    with pytest.raises(PermissionError, match="source-bound action"):
                        forged.require_binding(clock, source)
                with pytest.raises(ValueError, match="before the authenticated origin"):
                    clock.clock_at(source, ORIGIN_INDEX - 1, _ignore, _ignore)
                with pytest.raises(PermissionError, match="different source owner"):
                    clock.require_binding(other)
                for index, expected in (
                    (ORIGIN_INDEX, 19_999_999_999),
                    (ORIGIN_INDEX + 1, 20_000_000_091),
                ):
                    cut = locate_source(
                        clock,
                        source,
                        LiteralIndexQuery(index, _ignore, _ignore),
                        _ignore,
                        _ignore,
                    )
                    assert literal_cut(cut, index, _ignore, _ignore).value() == expected
                with pytest.raises(ArithmeticError, match="exact guard"):
                    locate_source(
                        clock,
                        source,
                        LiteralIndexQuery(ORIGIN_INDEX - 1, _ignore, _ignore),
                        _ignore,
                        _ignore,
                    )
    finally:
        foreign.close()
        baseline.close()
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_guarded_clock_refusal_releases_scratch() -> None:
    owner = RankFreeCommaTerm(1, max_states=10_000, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        with lease(owner).checked_index() as source:
            before = source.ledger.nodes
            handle = source.ledger.register("test-crt-refusal", "comma_query_artifact")
            with LedgerReservation(source.ledger, handle) as reservation:
                with pytest.raises(BlockContextBudgetExceeded):
                    build_crt_weighted_clock(
                        source, _ignore, _ignore, lambda n: reservation.reserve(nodes=n)
                    )
            assert source.ledger.nodes == before
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


@pytest.mark.parametrize("preissued", [False, True])
def test_clock_scratch_refusal_retires_only_new_receipt(preissued: bool) -> None:
    from number_compiler.sequences.comma.source_clock_observation import try_crt_clock

    owner = RankFreeCommaTerm(ORIGIN_INDEX, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        owner_lease = lease(owner)
        with patch.dict(environ, {"NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "1"}):
            with owner_lease.checked_index() as source:
                existing = (
                    source.weighted_clock(_ignore, _ignore) if preissued else None
                )
                # Source acquisition legitimately retains its checked cycle and
                # prefix.  Isolate the provisional clock's reservation from
                # those source-owned caches before checking rollback.
                cycle = source.clock_cycle(_ignore)
                prefix = source.clock_prefix_program(_ignore)
                before = source.ledger.snapshot()
            with patch.object(
                CRTWeightedClock,
                "clock_at",
                side_effect=BlockContextBudgetExceeded("test scratch refusal"),
            ):
                assert (
                    try_crt_clock(owner_lease, ORIGIN_INDEX, _ignore, _ignore) is None
                )
            with owner_lease.checked_index() as source:
                assert source.existing_weighted_clock() is existing
                assert source.clock_cycle(_ignore) is cycle
                assert source.clock_prefix_program(_ignore) is prefix
                after = source.ledger.snapshot()
                assert (after.nodes, after.entries) == (before.nodes, before.entries)
                if not preissued:
                    clocks = [
                        item
                        for item in after.inventory
                        if item.name == "comma-weighted-clock"
                    ]
                    assert len(clocks) == 1
                    assert (clocks[0].nodes, clocks[0].entries) == (0, 0)
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_default_consumers_reuse_a_preissued_clock(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    powered_index = "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX"
    later = 10**12
    baseline = RankFreeCommaTerm(ORIGIN_INDEX, shared_cache=False)
    owner = RankFreeCommaTerm(ORIGIN_INDEX, shared_cache=False)
    try:
        with monkeypatch.context() as disabled:
            disabled.setenv(powered_index, "0")
            expected_clock = baseline.clock()
            expected_later = lease(baseline).nth(
                later - 1, charge_work=_ignore, charge_bits=_ignore
            )
        owner.require_certified_public_prefix()
        source_lease = lease(owner)
        with source_lease.checked_index() as source:
            issued = source.weighted_clock(_ignore, _ignore, contracted_only=True)
        monkeypatch.delenv(powered_index, raising=False)
        for path in (
            "crt_weighted_clock.build_crt_weighted_clock",
            "indexed_source_cycle.source20_cycle_cut_from_blocks",
            "source_clock_observation.read_legacy_clock",
            "source_clock_cache._fold",
        ):
            monkeypatch.setattr(
                f"number_compiler.sequences.comma.{path}",
                _unexpected_clock_work,
            )
        # The dedicated first-round cut still precedes weighted selection.
        assert owner.materialize() == 19_999_999_999
        assert owner.ledger.counters.get("comma_crt_selected_phases", 0) == 0
        assert (
            source_lease.nth(later - 1, charge_work=_ignore, charge_bits=_ignore)
            == expected_later
        )
        assert owner.ledger.counters["comma_crt_selected_phases"] > 0
        owner.prepare_clock()
        assert owner.ledger.counters["comma_crt_clock_observations"] == 1
        assert owner.clock() == expected_clock
        cut = source_lease.cycle_entry_cut(
            2, ScaledEntryOffset(0, 0, 0), charge_work=_ignore, charge_bits=_ignore
        )
        assert cut is not None and cut.base_clock is not None
        assert cut.word(0, 4, charge_work=_ignore, charge_bits=_ignore) == (3, 0, 0, 0)
        with source_lease.checked_index() as source:
            assert source.existing_weighted_clock() is issued
            with monkeypatch.context() as forged:
                forged.setattr(source, "_weighted_seal", ())
                with pytest.raises(PermissionError, match="lost its source geometry"):
                    source_lease.nth(
                        later - 1, charge_work=_ignore, charge_bits=_ignore
                    )
    finally:
        baseline.close()
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def _unexpected_clock_work(*args: object, **kwargs: object) -> None:
    raise AssertionError(
        "the query acquired an unrequested clock or reopened a visitor"
    )


@pytest.mark.parametrize("preissued", [False, True])
def test_clock_default_requires_receipt_and_opt_out_still_refuses_it(
    monkeypatch: pytest.MonkeyPatch, preissued: bool
) -> None:
    powered_index = "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX"
    owner = RankFreeCommaTerm(
        ORIGIN_INDEX + INITIAL_SAFE_OFFSET + 1, shared_cache=False
    )
    try:
        owner.require_certified_public_prefix()
        source_lease = lease(owner)
        with source_lease.checked_index() as source:
            prior = (
                source.weighted_clock(_ignore, _ignore, contracted_only=True)
                if preissued
                else None
            )
        if preissued:
            monkeypatch.setenv(powered_index, "0")
        else:
            monkeypatch.delenv(powered_index, raising=False)
        for path in (
            "crt_weighted_clock.build_crt_weighted_clock",
            "weighted_index_locator.locate_source",
            "source_clock_observation.try_crt_clock",
            "cycle_entry_readout._issued_relative_clock",
        ):
            monkeypatch.setattr(
                f"number_compiler.sequences.comma.{path}",
                _unexpected_clock_work,
            )
        value = owner.materialize()
        assert value >= 2 * 10**10 - 1
        assert (
            owner.clock()["represented_transitions"]
            == ORIGIN_INDEX + INITIAL_SAFE_OFFSET
        )
        cut = source_lease.cycle_entry_cut(
            0, ScaledEntryOffset(0, 0, 0), charge_work=_ignore, charge_bits=_ignore
        )
        assert cut is not None
        assert cut.word(0, 4, charge_work=_ignore, charge_bits=_ignore) == (3, 0, 0, 0)
        with source_lease.checked_index() as source:
            assert source.existing_weighted_clock() is prior
    finally:
        owner.close()


@pytest.mark.parametrize(
    "offset", (INITIAL_SAFE_OFFSET + 1, INITIAL_STOP_OFFSET - 1, INITIAL_STOP_OFFSET)
)
def test_checked_first_fork_clock_does_not_need_a_round_visitor(
    monkeypatch: pytest.MonkeyPatch, offset: int
) -> None:
    from number_compiler.sequences.comma import source_clock_observation

    owner = RankFreeCommaTerm(ORIGIN_INDEX + offset, shared_cache=False)
    expected_owner = RankFreeCommaTerm(ORIGIN_INDEX + offset, shared_cache=False)
    try:
        with monkeypatch.context() as legacy:
            legacy.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "0")
            expected = expected_owner.clock()
        monkeypatch.delenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", raising=False)
        monkeypatch.setattr(
            source_clock_observation, "read_legacy_clock", _unexpected_clock_work
        )
        assert owner.clock() == expected
        assert owner.ledger.counters.get("comma_index_round_decodes", 0) == 1
        assert owner.ledger.counters.get("comma_index_cycle_decodes", 0) == 0
    finally:
        expected_owner.close()
        owner.close()
