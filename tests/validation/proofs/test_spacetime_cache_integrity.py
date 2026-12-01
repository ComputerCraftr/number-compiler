from __future__ import annotations

import gc
from pathlib import Path

from devtools.verification.block_composed import ComposedBlockEffect
from number_compiler.arithmetic.contracts.block_effect import BoundarySide
from number_compiler.arithmetic.fields.dyadic_tile import (
    DyadicTile,
    join,
    leaf,
    mirror_tile,
)
from number_compiler.hashlife.execution.tile_kernel import PrimitiveTileKernelAdapter
from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.sequences.collatz.execution.block_power import PoweredCollatzTerm
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm
from tests.support.diamond_halos import suffix_parity
from tests.support.source_policy import module_sources


def test_persistent_macro_key_retains_canonical_tile_identity() -> None:
    source = join(join(leaf(1), leaf(2)), join(leaf(3), leaf(4)))
    mirrored = mirror_tile(source)
    original_id = mirrored.node_id

    # Persistent macro keys retain canonical tile objects directly. The global
    # dyadic arena also owns them strongly, so construction-order IDs cannot churn.
    retained = {mirrored: "memo"}
    del mirrored
    gc.collect()

    rebuilt = mirror_tile(source)
    assert rebuilt.node_id == original_id
    assert retained[rebuilt] == "memo"


def test_recursive_carrier_bulk_and_leaf_traversal_share_one_state_identity() -> None:
    from devtools.verification.block_power import power_block_effect

    effect = power_block_effect(base=10, exponent=8).root
    assert isinstance(effect, ComposedBlockEffect)
    start = effect.initial(BoundarySide.LEFT)
    blank = effect.blank
    values = (blank, 7, blank, blank)
    tile = join(
        join(leaf(values[0]), leaf(values[1])), join(leaf(values[2]), leaf(values[3]))
    )

    # Exercise both aligned and non-aligned action-stream offsets.
    prefix = effect.advance(BoundarySide.LEFT, start, 5)
    for incoming in (start, prefix):
        bulk = effect.advance_effect_tile_macro(
            effect, BoundarySide.LEFT, incoming, tile
        )
        scalar = incoming
        for symbol in values:
            scalar = effect.advance(BoundarySide.LEFT, scalar, symbol)
        assert bulk is scalar


def test_lazy_range_hit_is_not_counted_on_computed_miss() -> None:
    from number_compiler.arithmetic.contracts.block_kernel import BaseBlockEffect
    from number_compiler.hashlife.observation.hashlife_projection import (
        HashLifeBlockIndex,
    )
    from number_compiler.hashlife.observation.tile_projection import LazyProjection

    effect = BaseBlockEffect(10)
    index = HashLifeBlockIndex(effect, (7, 18, 7), logical_length=16)
    projection = index.audit_snapshot().lazy_application
    assert type(projection) is LazyProjection
    runtime = projection.scheduler
    application = projection.validated_application()
    request = (application.action, application.source, application.wiring)
    assert isinstance(runtime.adapter, PrimitiveTileKernelAdapter)
    first = runtime.adapter.compile_interface(*request)
    after_first = runtime.ledger.snapshot()
    assert after_first.counters["powered_interface_publications"] > 0
    assert runtime.adapter.compile_interface(*request) == first
    after_second = runtime.ledger.snapshot()
    assert (
        after_second.counters["powered_interface_early_hits"]
        == after_first.counters.get("powered_interface_early_hits", 0) + 1
    )
    assert (
        after_second.counters["powered_interface_publications"]
        == after_first.counters["powered_interface_publications"]
    )
    metrics = index.metrics()
    assert metrics.resource_accounting_mismatch == 0
    assert (
        metrics.spacetime_boundary_advance_cache_hits
        == after_second.counters["powered_interface_early_hits"]
    )
    assert metrics.spacetime_boundary_advance_cache_misses == (
        after_second.counters["powered_interface_requests"]
        - after_second.counters["powered_interface_early_hits"]
    )
    assert (
        metrics.spacetime_boundary_advance_cache_publication_requests
        == after_second.counters["powered_interface_publication_requests"]
    )
    assert (
        metrics.spacetime_boundary_advance_cache_publications
        == after_second.counters["powered_interface_publications"]
    )
    assert (
        metrics.spacetime_boundary_advance_cache_late_aliases
        == after_second.counters.get("powered_interface_late_aliases", 0)
    )


def test_public_metrics_separate_source_images_from_generic_spacetime_caches() -> None:
    terms = (ReverseAddPoweredTerm(196, 32), PoweredCollatzTerm(27, 32))
    hit_counters = ("source_image_projection_hits", "microblock_hits")
    for term, expected, hit_counter in zip(terms, (8, 0), hit_counters, strict=True):
        assert term.digit(0) == expected
        metrics = term.metrics()
        counters = metrics.resource_work_counters
        assert counters["source_image_application_publications"] > 0
        assert counters["source_image_projection_publications"] == 1
        assert counters["source_image_projection_misses"] == 1
        assert metrics.bounded_application_enabled == 0

        # Production reverse/add and Collatz no longer enter the generic
        # recursive occurrence/macro-cache carrier at all.  Those compatibility
        # families stay visible specifically so a regression is a nonzero value.
        family_entries = (
            metrics.spacetime_tile_advance_cache_entries
            + metrics.spacetime_boundary_advance_cache_entries
            + metrics.spacetime_reverse_boundary_advance_cache_entries
            + metrics.spacetime_tile_output_entries
            + metrics.spacetime_boundary_output_cache_entries
            + metrics.spacetime_sparse_transition_cache_entries
        )
        assert metrics.spacetime_macro_cache_entries == family_entries == 0
        assert metrics.spacetime_macro_cache_hits == 0
        assert metrics.spacetime_macro_cache_misses == 0
        assert metrics.scalar_emit_cache_entries == 0
        assert metrics.scalar_emit_cache_hits == 0
        assert metrics.scalar_emit_cache_misses == 0
        assert metrics.retained_cache_entries > 0
        assert term.digit(0) == expected
        warm = term.metrics().resource_work_counters
        assert warm[hit_counter] == counters.get(hit_counter, 0) + 1
        for name in (
            "source_image_application_publications",
            "source_image_projection_publications",
        ):
            assert warm[name] == counters[name]
        assert warm.get("source_image_cache_clears", 0) == 0


def test_lazy_production_retains_only_registered_scoped_programs_and_summaries() -> (
    None
):
    from number_compiler.arithmetic.contracts.scoped_handles import ArenaHandle

    term = ReverseAddPoweredTerm(196, 32)
    term.digit(0)
    term.metrics()
    audit = collect_ledger_metrics(term.resource_ledger)
    assert audit.resource_audit_complete == 1
    assert audit.forbidden_future_payloads == 0
    assert audit.resource_inventory
    retained = tuple(item for item in audit.resource_inventory if item.entries)
    assert {item.role for item in retained} >= {
        "source_image",
        "source_image_application",
        "source_image_projection",
        "reverse_original_source",
    }
    assert all(item.observed_entries == item.entries for item in retained)
    assert all(item.payloads_registered for item in retained)
    assert all(
        isinstance(root, ArenaHandle) for item in retained for root in item.roots
    )


def test_unowned_global_source_tiles_are_reclaimable() -> None:
    import weakref

    symbols = (918273641, 918273642, 918273643, 918273644)
    tile = join(
        join(leaf(symbols[0]), leaf(symbols[1])),
        join(leaf(symbols[2]), leaf(symbols[3])),
    )
    old = weakref.ref(tile)
    del tile
    gc.collect()
    assert old() is None
    rebuilt = join(
        join(leaf(symbols[0]), leaf(symbols[1])),
        join(leaf(symbols[2]), leaf(symbols[3])),
    )
    assert rebuilt is not None
    assert rebuilt.left is not None
    assert rebuilt.right is not None
    assert rebuilt.left.left is not None
    assert rebuilt.right.right is not None
    assert (
        rebuilt.left.left.symbol == symbols[0]
        and rebuilt.right.right.symbol == symbols[3]
    )


def test_mirror_is_a_canonical_involutive_tile_action() -> None:
    tile = join(join(leaf(1), leaf(2)), join(leaf(3), leaf(4)))
    reflected = mirror_tile(tile)
    assert mirror_tile(tile) is reflected
    assert mirror_tile(reflected) is tile


def test_composed_hashlife_has_one_registered_owner_per_retained_container() -> None:
    for term in (ReverseAddPoweredTerm(196, 32), PoweredCollatzTerm(27, 32)):
        term.digit(0)
        audit = collect_ledger_metrics(term.resource_ledger)
        assert audit.resource_audit_complete == 1
        assert audit.forbidden_future_payloads == 0
        inventory = audit.resource_inventory
        assert len({item.owner for item in inventory}) == len(inventory)
        assert len({item.name for item in inventory}) == len(inventory)
        containers = tuple(
            term.resource_ledger.account_status(item.owner).container_identity
            for item in inventory
        )
        bindings = tuple(identity for identity in containers if identity is not None)
        assert bindings and len(set(bindings)) == len(bindings)
        for item, identity in zip(inventory, containers, strict=True):
            if identity is None:
                assert item.observed_entries is None
                assert item.entries == item.nodes == 0 and not item.roots
            else:
                assert item.accounting_delta == 0
                assert item.observed_nodes == item.nodes


def test_collatz_compiler_syntax_is_separate_from_lazy_application_work() -> None:
    term = PoweredCollatzTerm(27, 32)
    before = term.metrics()
    term.digit(0)
    metrics = term.metrics()
    assert metrics.scalar_emit_compiler_probes == metrics.scalar_emit_cache_entries == 0
    assert metrics.compiler_symbolic_output_row_cache_entries == 0
    assert metrics.compiler_program_nodes > 0
    # Compiler syntax owns the program. The source-image store owns the
    # separately inventoried physical application and its requested projection.
    work = metrics.resource_work_counters
    assert (
        before.resource_work_counters.get("source_image_application_publications", 0)
        == 0
    )
    assert work["source_image_application_publications"] == 1
    assert work["source_image_projection_publications"] == 1
    assert metrics.application_program_nodes == 0
    assert metrics.action_program_nodes == (
        metrics.compiler_program_nodes + metrics.application_program_nodes
    )
    assert metrics.compiler_retained_execution_nodes == metrics.compiler_program_nodes
    assert before.point_queries == 0 and metrics.point_queries == 1


def test_lazy_carrier_metrics_expose_programs_without_duplicate_finite_domains() -> (
    None
):
    term = PoweredCollatzTerm(27, 32)
    term.digit(0)
    metrics = term.metrics()
    assert metrics.mixed_finite_carrier_layers == 0
    assert (
        metrics.functional_carrier_layers_left
        == metrics.partition_carrier_layers_left
        == 0
    )
    assert (
        metrics.recursive_carrier_layers_left
        == metrics.first_recursive_exponent_left
        == 0
    )
    assert (
        metrics.sparse_carrier_layers_left == metrics.sparse_carrier_layers_right == 0
    )
    assert (
        metrics.first_sparse_exponent_left == metrics.first_sparse_exponent_right == 0
    )
    assert metrics.max_partition_domain_left == 0
    assert metrics.compiler_program_nodes > 0 and metrics.application_program_nodes == 0
    assert metrics.resource_work_counters["source_image_application_publications"] == 1
    assert metrics.resource_work_counters["source_image_projection_publications"] == 1
    assert metrics.action_program_nodes == (
        metrics.compiler_program_nodes + metrics.application_program_nodes
    )
    audit = collect_ledger_metrics(term.resource_ledger)
    assert audit.resource_audit_complete == 1
    assert audit.retained_unbounded_future_integers == 0


def test_higher_carrier_has_no_eager_composed_universe_cutoff() -> None:
    import devtools.verification.block_composed as composed

    text = Path(composed.__file__).read_text()
    assert "first.exponent) <= 8" not in text
    assert "max_states=4096" not in text
    from devtools.verification.block_recursive import _RecursiveResidualAction
    from number_compiler.arithmetic.contracts.block_effect import BlockContextBudget
    from number_compiler.arithmetic.contracts.block_kernel import BaseBlockEffect

    atom = BaseBlockEffect(3)
    effect = ComposedBlockEffect(
        atom, atom, budget=BlockContextBudget(), _force_recursive=True
    )
    assert all(
        isinstance(effect.initial(side), _RecursiveResidualAction)
        for side in BoundarySide
    )


def test_late_partition_alias_and_cache_compaction_paths_are_deleted() -> None:
    import devtools.verification.block_partition as partition
    import devtools.verification.block_spacetime_runtime as spacetime
    import number_compiler.arithmetic.contracts.block_effect as core

    partition_source, spacetime_source, core_source = module_sources(
        partition, spacetime, core
    )
    assert "refine_partition_behavioral_aliases" not in partition_source
    assert "canonical_representative" not in partition_source
    assert "_compact_canonical_state_caches" not in spacetime_source
    assert "effect_cache_owners" not in core_source
    assert "release_cache(" not in core_source

    import devtools.verification.spacetime_boundary as boundary

    boundary_source = Path(boundary.__file__).read_text()
    assert "class SpacetimeBoundary" not in boundary_source
    assert "intern_boundary(" not in boundary_source


def test_retained_cache_accounting_matches_independently_observed_containers() -> None:
    for term in (ReverseAddPoweredTerm(196, 32), PoweredCollatzTerm(27, 32)):
        term.digit(0)
        metrics = term.metrics()
        audit = collect_ledger_metrics(term.resource_ledger)
        assert audit.resource_audit_complete == 1
        assert audit.forbidden_future_payloads == 0
        assert metrics.raw_spacetime_boundary_cache_entries == 0
        assert metrics.retained_cache_accounting_delta == 0
        inventory = audit.resource_inventory
        active = tuple(item for item in inventory if item.entries or item.nodes)
        assert all(item.observed_entries == item.entries for item in active)
        assert all(item.observed_nodes == item.nodes for item in active)
        actual_entries = sum(item.observed_entries or 0 for item in inventory)
        actual_nodes = sum(item.observed_nodes or 0 for item in inventory)
        assert (
            metrics.retained_cache_entries
            == metrics.budgeted_cache_entries
            == actual_entries
        )
        assert metrics.resource_ledger_nodes == actual_nodes
        assert (
            metrics.total_hashlife_retained_entries
            == metrics.cache_slots
            == actual_entries
        )
        assert (
            metrics.compiler_retained_cache_entries
            + metrics.query_retained_cache_entries
            + metrics.source_index_cache_entries
            == actual_entries
        )


def test_metrics_do_not_attribute_other_indices_work_to_an_existing_index() -> None:
    reverse = ReverseAddPoweredTerm(196, 32)
    reverse.digit(0)
    before = reverse.metrics()
    collatz = PoweredCollatzTerm(27, 32)
    collatz.digit(0)
    after, other = reverse.metrics(), collatz.metrics()
    for name in (
        "resource_ledger_entries",
        "resource_ledger_nodes",
        "resource_work_counters",
        "canonical_tile_arena_nodes_query",
        "canonical_tile_intern_misses_query",
        "compiler_program_nodes",
        "application_program_nodes",
    ):
        assert getattr(before, name) == getattr(after, name)
    assert other.resource_work_counters["source_image_application_publications"] == 1
    assert other.canonical_tile_arena_nodes_query == 0
    assert other.compiler_retained_execution_nodes > 0
    assert other.query_retained_execution_nodes > 0
    assert other.resource_accounting_mismatch == 0
    assert collect_ledger_metrics(collatz.resource_ledger).resource_audit_complete == 1


def test_cold_miss_counters_match_new_entries_without_late_reinsertion() -> None:
    for term in (ReverseAddPoweredTerm(196, 64), PoweredCollatzTerm(27, 64)):
        term.digit(0)
        metrics = term.metrics()
        assert metrics.spacetime_tile_advance_repeated_cold_misses == 0
        assert metrics.spacetime_tile_output_repeated_cold_misses == 0
        assert metrics.scalar_emit_repeated_cold_misses == 0
        assert metrics.recursive_value_repeated_cold_misses == 0


def test_hashlife_tile_budget_counts_generated_quadtree_not_only_source_roots() -> None:
    import pytest

    from devtools.verification.block_power import power_block_effect
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.hashlife.observation.hashlife_projection import (
        HashLifeBlockIndex,
    )

    power = power_block_effect(base=10, exponent=32)
    assert power.root is not None
    # The source fits, but the complete finite kernel and executable actions
    # share the same node budget. Rejection may occur during kernel admission,
    # before a query, and must not wait for a future exact-tree allocation.
    with pytest.raises(BlockContextBudgetExceeded):
        index = HashLifeBlockIndex(
            power.root,
            (7, 18, 7),
            logical_length=35,
            max_tile_nodes=64,
        )
        index.direct_powered_point(0)


def test_core_hashlife_semantics_do_not_trust_construction_order_tile_ids() -> None:
    from devtools.verification.spacetime_boundary import tile_uniform_symbol
    from tests.validation.proofs.support.finite_tile_action import (
        FiniteTileActionArena,
    )

    # Deliberately manufacture non-interned tiles with colliding diagnostic IDs.
    # Core semantic caches/traversals must use canonical objects/structure rather
    # than silently treating node_id as semantic identity.
    left = DyadicTile(10_000_001, 0, symbol=1)
    right = DyadicTile(10_000_002, 0, symbol=2)
    other_left = DyadicTile(10_000_001, 0, symbol=3)
    other_right = DyadicTile(10_000_002, 0, symbol=4)
    first_parent = join(left, right)
    second_parent = join(other_left, other_right)
    assert first_parent is not second_parent
    assert first_parent.left is not None
    assert first_parent.right is not None
    assert (first_parent.left.symbol, first_parent.right.symbol) == (1, 2)
    assert second_parent.left is not None
    assert second_parent.right is not None
    assert (second_parent.left.symbol, second_parent.right.symbol) == (3, 4)

    # The uniform-symbol memo has the same adversarial property: two distinct
    # objects may carry the same diagnostic ID without sharing semantics.
    same_id_one = DyadicTile(10_000_003, 0, symbol=1)
    same_id_two = DyadicTile(10_000_003, 0, symbol=2)
    assert tile_uniform_symbol(same_id_one) == 1
    assert tile_uniform_symbol(same_id_two) == 2

    finite = suffix_parity()
    arena = FiniteTileActionArena(finite)
    side = BoundarySide.RIGHT
    start = finite.initial(side)
    first = DyadicTile(10_000_004, 1, left=left, right=right)
    altered_left = DyadicTile(left.node_id, 0, symbol=2)
    second = DyadicTile(first.node_id, 1, left=altered_left, right=right)
    right_state = finite.advance(side, start, 2)
    expected = finite.advance(side, right_state, 1)
    altered = finite.advance(side, right_state, 2)
    assert expected != altered
    assert arena.apply(side, first, start) == expected
    assert arena.apply(side, second, start) == altered
    assert arena.apply(side, first, start) == expected


def test_standalone_finite_tile_action_reuse_counts_real_hits() -> None:
    from tests.validation.proofs.support.finite_tile_action import (
        FiniteTileActionArena,
    )

    effect = suffix_parity()
    arena = FiniteTileActionArena(effect)
    side = BoundarySide.RIGHT
    tile = join(join(leaf(1), leaf(2)), join(leaf(1), leaf(effect.blank)))
    start = effect.initial(side)
    before = arena.metrics()[1]
    first = arena.apply(side, tile, start)
    after_first = arena.metrics()[1]
    second = arena.apply(side, tile, start)
    after_second = arena.metrics()[1]
    assert second == first
    assert after_first.tile_cache_hits == before.tile_cache_hits
    assert after_second.tile_cache_hits == after_first.tile_cache_hits + 1
    assert after_second.unique_actions == after_first.unique_actions
