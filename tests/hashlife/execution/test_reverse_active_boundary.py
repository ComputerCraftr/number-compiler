"""Active reverse boundaries discharge primitive consumers without exact output."""

from __future__ import annotations

from dataclasses import replace
from typing import Never

import pytest

from number_compiler.arithmetic.contracts.block_effect import BoundarySide
from number_compiler.arithmetic.contracts.block_kernel import BaseBlockEffect
from number_compiler.hashlife.behavior.reverse_bound_output import ReverseBoundOutput
from number_compiler.hashlife.execution.causal_frames import (
    CausalTaskFrame,
    ExactReverseOutputFrame,
    InterfaceFrame,
    OutputBoundaryFrame,
    OutputChunkListFrame,
    ResidualFrame,
    ReverseBoundaryFrame,
    ReverseInterfaceFrame,
    ScanChunksFrame,
)
from number_compiler.hashlife.execution.tile_causal import CausalTileEngine
from number_compiler.hashlife.execution.tile_causal_boundary_step import (
    boundary_step as execute_boundary_step,
)
from number_compiler.hashlife.execution.tile_causal_interfaces import (
    CausalInterfacePayload,
    attach_bound_reverse_output,
)
from number_compiler.hashlife.execution.tile_causal_results import (
    PrimitiveCausalPorts,
    causal_result_key,
)
from number_compiler.hashlife.tiles.tile_boundaries import BoundaryTileView
from number_compiler.hashlife.tiles.tile_causal_interface_memo import (
    bind_reverse_output_request,
    causal_interface_key,
    publish_causal_interface,
)
from number_compiler.hashlife.tiles.tile_result_records import (
    PoweredResultKey,
    ReverseBoundOutputKey,
)
from number_compiler.hashlife.tiles.tile_results import ResultLease
from number_compiler.hashlife.tiles.tile_reverse_bound_output_memo import (
    publish_reverse_bound_output_leaf,
    publish_reverse_bound_output_parent,
)
from number_compiler.hashlife.tiles.tiles import TileLease
from number_compiler.resources.causal_stacks import CausalFrameStack, CausalResults
from number_compiler.resources.causal_types import CausalPrefix, CausalTaskValue
from number_compiler.resources.result_cache_kinds import (
    REVERSE_BOUND_OUTPUT_RETAINED_NODES,
)
from tests.arithmetic.contracts.test_tile_causal_private import scan
from tests.sequences.reverse_add.support.reverse_interface import (
    reverse_interface_payload,
)
from tests.support.causal_frames import run_causal_frame
from tests.support.tile_kernel import make_tile_from_symbols, make_tile_runtime


@pytest.mark.parametrize("producer_exponent", (2, 4))
@pytest.mark.parametrize("side", (0, 1))
def test_active_producer_uses_bound_transfer_before_exact_boundary(
    monkeypatch: pytest.MonkeyPatch,
    producer_exponent: int,
    side: int,
) -> None:
    import number_compiler.hashlife.execution.tile_causal as causal

    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    producer = adapter.power(primitive, producer_exponent)
    action = adapter.compose(producer, primitive)
    law = adapter.primitive_law(primitive)
    symbols = (0, 0, 0, 1)
    producer_ports = adapter.initial_ports(producer)
    produced: tuple[int, ...] = symbols
    for _ in range(producer_exponent):
        produced = scan(law, produced, producer_ports)
    consumer_state = adapter.initial_ports(primitive)[side]
    expected = consumer_state
    ordered_symbols = reversed(produced) if side else produced
    for symbol in ordered_symbols:
        expected = law.advance(BoundarySide(side), expected, symbol)

    with make_tile_from_symbols(tiles, adapter, primitive, symbols) as source:
        boundary_view = BoundaryTileView(source.tile, 0, len(symbols), side)
        prefix = CausalPrefix(
            action,
            side,
            producer_ports[side],
            consumer_state,
            boundary_view,
        )
        engine = CausalTileEngine(scheduler)
        if producer_exponent == 4:
            prepared = run_causal_frame(
                engine,
                ReverseBoundaryFrame(
                    (
                        producer,
                        side,
                        boundary_view,
                        engine.initial_state(producer, side, prefix.producer_seed),
                        engine.initial_state(producer, 1 - side),
                    ),
                ),
                tile_result=False,
            )
            assert type(prepared) is ReverseBoundOutput

        def forbidden(*_args: object, **_kwargs: object) -> Never:
            raise AssertionError("active transfer constructed an exact future boundary")

        def guarded_boundary_step(
            active_engine: CausalTileEngine,
            active_frame: CausalTaskFrame,
            active_frames: CausalFrameStack[CausalTaskFrame],
            active_values: CausalResults[CausalTaskValue],
        ) -> bool:
            if (
                isinstance(active_frame, OutputBoundaryFrame)
                and active_frame.args[0] == producer
            ):
                forbidden()
            if not isinstance(
                active_frame,
                (OutputBoundaryFrame, OutputChunkListFrame, ScanChunksFrame),
            ):
                return False
            return execute_boundary_step(
                active_engine, active_frame, active_frames, active_values
            )

        monkeypatch.setattr(causal, "boundary_step", guarded_boundary_step)
        complete_direct = scheduler.complete_direct

        def guarded_complete_direct(
            root: PoweredResultKey,
            *,
            checked_miss: bool = False,
        ) -> ResultLease:
            if root.action == producer:
                forbidden()
            return complete_direct(root, checked_miss=checked_miss)

        monkeypatch.setattr(scheduler, "complete_direct", guarded_complete_direct)
        try:
            observed = run_causal_frame(
                engine,
                ResidualFrame(
                    (
                        action,
                        side,
                        prefix,
                        engine.initial_state(producer, 1 - side),
                    ),
                ),
                tile_result=False,
            )
            assert observed == expected
            assert ledger.counters["reverse_active_transfer_evaluations"] > 0
            assert ledger.counters["reverse_boundary_extent_discharged"] == len(symbols)
            exact_fallbacks = ledger.counters.get(
                "tile_causal_boundary_output_completions", 0
            )
            if producer_exponent == 2:
                assert exact_fallbacks == 0
            else:
                assert exact_fallbacks > 0
        finally:
            for lease in reversed(engine.lease_workspace.tiles):
                lease.close()
            engine.release_workspace()


def test_bound_output_cannot_be_replaced_on_an_issued_occurrence() -> None:
    _, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    with make_tile_from_symbols(tiles, adapter, primitive, (0, 1)) as source:
        engine = CausalTileEngine(scheduler)
        observed = run_causal_frame(
            engine,
            ReverseInterfaceFrame(
                (
                    primitive,
                    source.tile,
                    *adapter.initial_ports(primitive),
                ),
            ),
            tile_result=False,
        )
        assert type(observed) is CausalInterfacePayload
        assert type(observed.bound_reverse_output) is ReverseBoundOutput
        with pytest.raises(ValueError, match="occurrence proof"):
            replace(
                observed,
                bound_reverse_output=ReverseBoundOutput.leaf(3, 4),
            )
        engine.release_workspace()


def test_bound_output_cannot_be_published_for_another_request() -> None:
    _, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    ports = adapter.initial_ports(primitive)
    wiring = adapter.wiring(primitive)
    with (
        make_tile_from_symbols(tiles, adapter, primitive, (0, 1)) as source,
        make_tile_from_symbols(tiles, adapter, primitive, (1, 0)) as other,
    ):
        engine = CausalTileEngine(scheduler)
        observed = run_causal_frame(
            engine,
            ReverseInterfaceFrame((primitive, source.tile, *ports)),
            tile_result=False,
        )
        assert type(observed) is CausalInterfacePayload
        other_result = causal_result_key(
            scheduler.results,
            primitive,
            other.tile,
            PrimitiveCausalPorts(*ports),
            wiring,
        )
        before = scheduler.ledger.snapshot()
        with pytest.raises(ValueError, match="belongs to another request"):
            publish_causal_interface(
                scheduler.results,
                causal_interface_key(
                    other_result,
                    observation="reverse-output-carry",
                ),
                observed,
            )
        after = scheduler.ledger.snapshot()
        assert (after.entries, after.nodes) == (before.entries, before.nodes)
        engine.release_workspace()


@pytest.mark.parametrize("warm", (False, True))
def test_bound_output_radix_must_match_its_producer_request(warm: bool) -> None:
    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    ports = adapter.initial_ports(primitive)
    with make_tile_from_symbols(tiles, adapter, primitive, (0, 1)) as source:
        engine = CausalTileEngine(scheduler)
        observed_frame = (
            ReverseInterfaceFrame((primitive, source.tile, *ports))
            if warm
            else InterfaceFrame((primitive, source.tile, *ports))
        )
        observed = run_causal_frame(
            engine,
            observed_frame,
            tile_result=False,
        )
        assert type(observed) is CausalInterfacePayload
        result_key = causal_result_key(
            scheduler.results,
            primitive,
            source.tile,
            PrimitiveCausalPorts(*ports),
            adapter.wiring(primitive),
        )
        key = causal_interface_key(result_key, observation="reverse-output-carry")
        plain = CausalInterfacePayload(
            observed.interface,
            observed.incoming_ports,
            observed.outgoing_ports,
            observed.level,
            observed.active,
            observed.physical_ticks,
            observed.event_weight,
            observed.frame_shift,
        )
        forged = bind_reverse_output_request(
            key,
            attach_bound_reverse_output(plain, ReverseBoundOutput.leaf(4, 1)),
        )
        before = ledger.entries, ledger.nodes, ledger.inventory()
        with pytest.raises(ValueError, match="another radix"):
            publish_causal_interface(scheduler.results, key, forged)
        assert (ledger.entries, ledger.nodes, ledger.inventory()) == before
        assert (scheduler.results.audit_snapshot().memo.get(key) is not None) is warm
        engine.release_workspace()


def test_completed_producer_builds_bound_summary_from_exact_tile(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.hashlife.execution import (
        tile_causal_interface_step as interface_step,
    )

    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    producer = adapter.power(primitive, 4)
    ports = adapter.initial_ports(producer)
    wiring = adapter.wiring(producer)
    with (
        make_tile_from_symbols(tiles, adapter, primitive, (0, 0, 0, 1)) as source,
        scheduler.complete(producer, source.tile, ports, wiring),
    ):
        engine = CausalTileEngine(scheduler)

        def forbidden(*_args: object, **_kwargs: object) -> Never:
            raise AssertionError("completed producer replayed temporal descendants")

        monkeypatch.setattr(interface_step, "_leaf", forbidden)
        monkeypatch.setattr(scheduler, "complete_direct", forbidden)
        observed = reverse_interface_payload(engine, producer, source.tile)
        assert ledger.counters["reverse_exact_output_summary_evaluations"] == 1
        assert (
            run_causal_frame(
                engine,
                ReverseInterfaceFrame(
                    (
                        producer,
                        source.tile,
                        engine.initial_state(producer, 0),
                        engine.initial_state(producer, 1),
                    ),
                ),
                tile_result=False,
            )
            == observed
        )
        assert ledger.counters["reverse_exact_output_summary_evaluations"] == 1
        engine.release_workspace()


def test_exact_reverse_output_summary_reuses_canonical_tile_before_descent(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.hashlife.execution.tile_causal_interface_step as step

    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    with make_tile_from_symbols(tiles, adapter, primitive, (0, 1, 2, 3)) as source:
        engine = CausalTileEngine(scheduler)
        request = ExactReverseOutputFrame((source.tile,))
        expected = run_causal_frame(engine, request, tile_result=False)
        assert type(expected) is ReverseBoundOutput
        evaluations = ledger.counters["reverse_bound_output_evaluations"]
        publications = ledger.counters["reverse_bound_output_publications"]
        assert publications > 1

        def forbidden(*_args: object, **_kwargs: object) -> Never:
            raise AssertionError("warm exact summary visited canonical descendants")

        monkeypatch.setattr(step, "publish_reverse_bound_output_leaf", forbidden)
        monkeypatch.setattr(step, "publish_reverse_bound_output_parent", forbidden)
        actual = run_causal_frame(
            engine,
            ExactReverseOutputFrame((source.tile,)),
            tile_result=False,
        )
        assert actual == expected
        assert ledger.counters["reverse_bound_output_evaluations"] == evaluations
        assert ledger.counters["reverse_bound_output_publications"] == publications
        assert ledger.counters["reverse_bound_output_early_hits"] > 0
        assert (
            ReverseBoundOutputKey(source.tile)
            in scheduler.results.audit_snapshot().memo
        )


def test_reverse_output_summary_publication_is_atomic_and_inventoried() -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.resources.metric_collection import collect_ledger_metrics

    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    with make_tile_from_symbols(tiles, adapter, primitive, (1,)) as source:
        key = ReverseBoundOutputKey(source.tile)
        ledger.max_cache_entries = ledger.entries
        before = ledger.snapshot()
        with pytest.raises(BlockContextBudgetExceeded):
            publish_reverse_bound_output_leaf(scheduler.results, key)
        after = ledger.snapshot()
        assert (after.entries, after.nodes) == (before.entries, before.nodes)
        assert key not in scheduler.results.audit_snapshot().memo

        ledger.max_cache_entries = None
        publish_reverse_bound_output_leaf(scheduler.results, key)
        report = collect_ledger_metrics(ledger)
        row = next(
            item
            for item in report.resource_inventory
            if item.owner == scheduler.results.audit_snapshot().memo_owner
        )
        assert row.observed_entries == 1
        assert row.observed_nodes == REVERSE_BOUND_OUTPUT_RETAINED_NODES
        assert report.resource_accounting_mismatch == 0
        assert report.forbidden_future_payloads == 0


def test_reverse_output_snapshot_failure_releases_reserved_resources(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    with make_tile_from_symbols(tiles, adapter, primitive, (1,)) as source:
        key = ReverseBoundOutputKey(source.tile)
        before = ledger.entries, ledger.nodes

        def fail_snapshot(*_args: object, **_kwargs: object) -> Never:
            raise RuntimeError("injected reverse snapshot failure")

        monkeypatch.setattr(scheduler.results, "reverse_snapshot", fail_snapshot)
        with pytest.raises(RuntimeError, match="injected reverse snapshot failure"):
            publish_reverse_bound_output_leaf(scheduler.results, key)
        assert (ledger.entries, ledger.nodes) == before
        assert key not in scheduler.results.audit_snapshot().memo


def test_reverse_output_parent_rejects_a_forged_child_summary() -> None:
    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    with make_tile_from_symbols(tiles, adapter, primitive, (0, 1)) as source:
        node = tiles.resolve(source.tile)
        assert node.left is not None and node.right is not None
        left = publish_reverse_bound_output_leaf(
            scheduler.results, ReverseBoundOutputKey(node.left)
        )
        right = publish_reverse_bound_output_leaf(
            scheduler.results, ReverseBoundOutputKey(node.right)
        )
        key = ReverseBoundOutputKey(source.tile)
        before = ledger.entries, ledger.nodes
        with pytest.raises(
            ValueError,
            match="reverse output parent differs from its completed children",
        ):
            publish_reverse_bound_output_parent(
                scheduler.results,
                key,
                ReverseBoundOutput.leaf(3, 2),
                right,
            )
        assert (ledger.entries, ledger.nodes) == before
        assert key not in scheduler.results.audit_snapshot().memo
        assert left == ReverseBoundOutput.leaf(3, 0)
        assert ledger.counters["reverse_bound_output_failures"] == 1


def test_reverse_output_summaries_are_non_owning_and_retire_with_tiles() -> None:
    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    with make_tile_from_symbols(tiles, adapter, primitive, (0, 1, 2, 3)) as source:
        engine = CausalTileEngine(scheduler)
        output = run_causal_frame(
            engine,
            ExactReverseOutputFrame((source.tile,)),
            tile_result=False,
        )
        assert type(output) is ReverseBoundOutput
        keys = tuple(
            key
            for key in scheduler.results.audit_snapshot().memo
            if type(key) is ReverseBoundOutputKey
        )
        assert len(keys) == 7
        row = ledger.inventory()[scheduler.results.audit_snapshot().memo_owner]
        charged_nodes = row.nodes
        assert charged_nodes == len(keys) * REVERSE_BOUND_OUTPUT_RETAINED_NODES

    assert all(key not in scheduler.results.audit_snapshot().memo for key in keys)
    row = ledger.inventory()[scheduler.results.audit_snapshot().memo_owner]
    assert row.nodes == (
        charged_nodes - len(keys) * REVERSE_BOUND_OUTPUT_RETAINED_NODES
    )
    assert row.observed_nodes == row.nodes


def test_reverse_output_recreation_after_eviction_is_charged_as_unknown() -> None:
    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    with make_tile_from_symbols(tiles, adapter, primitive, (0, 1, 2, 3)) as source:
        engine = CausalTileEngine(scheduler)
        request = ExactReverseOutputFrame((source.tile,))
        first = run_causal_frame(engine, request, tile_result=False)
        assert type(first) is ReverseBoundOutput
        first_publications = ledger.counters["reverse_bound_output_publications"]
        scheduler.results.clear()
        assert (
            ReverseBoundOutputKey(source.tile)
            not in scheduler.results.audit_snapshot().memo
        )
        assert ledger.counters["reverse_bound_output_evictions"] == first_publications

        second = run_causal_frame(
            engine,
            ExactReverseOutputFrame((source.tile,)),
            tile_result=False,
        )
        assert second == first
        assert (
            ledger.counters["reverse_bound_output_publications"]
            == 2 * first_publications
        )
        assert (
            ledger.counters[
                "reverse_bound_output_post_eviction_misses_attribution_unknown"
            ]
            > 0
        )


@pytest.mark.parametrize("side", (0, 1))
def test_composite_consumer_reuses_cached_causal_boundary(
    monkeypatch: pytest.MonkeyPatch,
    side: int,
) -> None:
    from number_compiler.hashlife.execution import (
        tile_causal_interface_step as interface_step,
    )

    ledger, tiles, adapter, primitive, scheduler = make_tile_runtime(BaseBlockEffect(3))
    pair = adapter.power(primitive, 2)
    action = adapter.compose(pair, pair)
    with make_tile_from_symbols(tiles, adapter, primitive, (0, 0, 0, 1)) as source:
        engine = CausalTileEngine(scheduler)
        pair_ports = adapter.initial_ports(pair)
        prefix = CausalPrefix(
            action,
            side,
            pair_ports[side],
            pair_ports[side],
            BoundaryTileView(source.tile, 0, 4, side),
        )
        request = ResidualFrame(
            (
                action,
                side,
                prefix,
                engine.initial_state(pair, 1 - side),
            ),
        )
        object.__setattr__(engine, "_hold_workspace", True)
        expected_lease: TileLease | None = None
        try:
            expected = run_causal_frame(engine, request, tile_result=False)
            assert ledger.counters.get("tile_causal_boundary_output_evaluations", 0) > 0
            assert isinstance(expected, CausalPrefix)
            assert expected.view is not None
            expected_lease = tiles.retain(expected.view.tile)
            before_hits = ledger.counters.get("tile_causal_boundary_output_hits", 0)
            before_evaluations = ledger.counters[
                "tile_causal_boundary_output_evaluations"
            ]
            scheduler.causal_workspace.clear()
            scheduler.causal_tasks.clear()

            def forbidden(*_args: object, **_kwargs: object) -> Never:
                raise AssertionError("warm composite consumer replayed a causal child")

            monkeypatch.setattr(interface_step, "_leaf", forbidden)
            monkeypatch.setattr(scheduler, "complete_direct", forbidden)
            observed = run_causal_frame(
                engine,
                ResidualFrame(
                    (
                        action,
                        side,
                        prefix,
                        engine.initial_state(pair, 1 - side),
                    ),
                ),
                tile_result=False,
            )
            assert observed == expected
            assert ledger.counters["tile_causal_boundary_output_hits"] > before_hits
            assert (
                ledger.counters["tile_causal_boundary_output_evaluations"]
                == before_evaluations
            )
        finally:
            if expected_lease is not None:
                expected_lease.close()
            object.__setattr__(engine, "_hold_workspace", False)
            engine.release_workspace()
