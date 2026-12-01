"""Schema-eight metric collection from one immutable ledger snapshot."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import fields, replace
from typing import TYPE_CHECKING, cast

from number_compiler.arithmetic.contracts.input_validation import object_mapping
from number_compiler.arithmetic.contracts.scoped_handles import ExactSource
from number_compiler.resources.cache_gc_metrics import cache_event_histograms
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import antihydra as _antihydra_keys
from number_compiler.resources.metric_keys import (
    arithmetic_functions as _functions_keys,
)
from number_compiler.resources.metric_keys import collatz as _collatz_keys
from number_compiler.resources.metric_keys import (
    double_reverse as _double_reverse_keys,
)
from number_compiler.resources.metric_keys import (
    hashlife_execution as _execution_keys,
)
from number_compiler.resources.metric_keys import (
    hashlife_interfaces as _interfaces_keys,
)
from number_compiler.resources.metric_keys import projection as _projection_keys
from number_compiler.resources.metric_keys import resources as _resources_keys
from number_compiler.resources.metric_keys import reverse_add as _reverse_add_keys
from number_compiler.resources.metric_keys import shared as _shared_keys
from number_compiler.resources.metric_records import LedgerMetrics
from number_compiler.resources.metric_registry import (
    ALGEBRAIC_FIELD_WORK_COUNTERS,
    DIAMOND_MEMO_ROLES,
    DIAMOND_WORK_COUNTERS,
    QUOTIENT_WORK_COUNTERS,
    SEMANTIC_ADAPTER_WORK_COUNTERS,
    observed_node_partition,
    schema7_inventory_values,
    schema7_work_values,
)
from number_compiler.resources.metric_replace import replace_metric
from number_compiler.resources.ownership import audit_execution_ownership
from number_compiler.resources.payload_audit import audit_registered_payloads
from number_compiler.resources.payload_containers import audit_mapping_items
from number_compiler.resources.payload_policy import normalize_payload_role
from number_compiler.resources.semantic_metric_registry import (
    SEMANTIC_OUTCOME_COUNTERS,
)
from number_compiler.resources.temporal_diagnostics import (
    collect_temporal_diagnostics,
)

if TYPE_CHECKING:
    from number_compiler.resources.unindexed_metrics import UnindexedMetrics


def _container_payload_values(container: object) -> Iterator[object]:
    mapping = object_mapping(container)
    if mapping is not None:
        yield from (item for _, item in audit_mapping_items(mapping))
    elif isinstance(container, Sequence):
        yield from cast(Sequence[object], container)


def collect_ledger_metrics(
    ledger: ResourceLedger, *, audit_payloads: bool = True
) -> LedgerMetrics:
    """Collect resource counts, optionally performing explicit graph audits.

    Public runtime metric snapshots pass ``audit_payloads=False`` and reuse a
    tracked audit cache. The default explicit audit always rechecks nested
    records that may have changed without a store mutation.
    """
    from number_compiler.arithmetic.carry.reverse_port_functions import (
        ReversePortFunction,
    )
    from number_compiler.arithmetic.carry.reverse_sector_transfer import (
        ReverseCarrySectorTransfer,
    )
    from number_compiler.hashlife.actions.tile_action_algebra import (
        retained_action_nodes,
    )
    from number_compiler.hashlife.execution.tile_application import TileApplication
    from number_compiler.hashlife.execution.tile_kernel import (
        PrimitiveTileKernelAdapter,
    )
    from number_compiler.hashlife.interfaces.diamond_kernel import (
        DiamondKernelArena,
        FiniteExpression,
        PrimitiveKernel,
    )
    from number_compiler.hashlife.interfaces.diamond_quotient import (
        DiamondQuotientArena,
    )
    from number_compiler.hashlife.interfaces.semantic_structures import LocalInterfaceID
    from number_compiler.hashlife.tiles.tile_boundaries import (
        BoundaryTileOperands,
        BoundaryTileView,
    )
    from number_compiler.hashlife.tiles.tile_result_records import (
        CausalInterfaceKey,
        CompletedResult,
        FusedInterfaceKey,
        NormalizedRegionKey,
        NormalizedRegionResult,
        PoweredInterfaceKey,
        PoweredResultKey,
        SpatialInterfaceKey,
    )
    from number_compiler.hashlife.tiles.tile_results import (
        CompletedResultArena,
        ResultLease,
    )
    from number_compiler.hashlife.tiles.tiles import TileArena, TileID
    from number_compiler.projection.point_response import PointResponse
    from number_compiler.resources.ownership import OwnershipAudit
    from number_compiler.resources.payload_policy import PayloadAudit

    def has_live_completed_root(root: object) -> bool:
        if type(root) is not TileApplication:
            return False
        application_snapshot = root.audit_snapshot()
        lease = application_snapshot.root_lease
        return (
            application_snapshot.closed is False
            and type(lease) is ResultLease
            and lease.audit_snapshot().closed is False
        )

    source_version = ledger.mutation_version
    snapshot = ledger.snapshot()
    root_signature = ledger.audit_root_signature() if not audit_payloads else None
    cached_audit = (
        None if audit_payloads else ledger.cached_payload_audit(root_signature)
    )
    audit_is_current = type(cached_audit) is PayloadAudit
    if audit_payloads:
        # Audits charge their bounded arithmetic; the retained inventory stays fixed.
        # Explicit audits ignore cached results so nested low-level mutations
        # are checked even when tracked stores and the shallow root signature match.
        audit = audit_registered_payloads(ledger, snapshot=snapshot, fresh=True)
        audit_is_current = True
    elif type(cached_audit) is PayloadAudit:
        audit = cached_audit
    else:
        audit = PayloadAudit(0, 0, 0)
    audit_counters = {
        _reverse_add_keys.REVERSE_PAIR_OUTPUT_AUDIT_ENTRIES,
        _reverse_add_keys.REVERSE_PAYLOAD_AUDIT_IDENTITY_OPERAND_BITS,
        _resources_keys.COLLATZ_D8_PAYLOAD_AUDIT_LOCAL_SYMBOLS,
        _resources_keys.DYADIC_PAYLOAD_AUDIT_BRANCH_STEPS,
        _resources_keys.DYADIC_PAYLOAD_AUDIT_OPERAND_BITS,
        _resources_keys.DYADIC_PAYLOAD_AUDIT_CYCLE_CHECKS,
        _resources_keys.DYADIC_PAYLOAD_AUDIT_COMPOSITIONS,
        _resources_keys.DYADIC_PAYLOAD_AUDIT_PREFIX_ADDITIONS,
        _resources_keys.DYADIC_PAYLOAD_AUDIT_RECONSTRUCTION_HITS,
        _execution_keys.SOURCE_IMAGE_SEAL_VALIDATION_VISITS,
        _antihydra_keys.MAHLER_SOURCE_VALIDATION_OPERAND_BITS,
        "antihydra_payload_audit_branch_steps",
        "antihydra_payload_audit_arithmetic_branch_steps",
        "antihydra_payload_audit_compositions",
        _antihydra_keys.ANTIHYDRA_PAYLOAD_AUDIT_PHYSICAL_STEPS,
        _antihydra_keys.ANTIHYDRA_PAYLOAD_AUDIT_ENDPOINT_OPERAND_BITS,
        _antihydra_keys.ANTIHYDRA_PAYLOAD_AUDIT_PROJECTION_FRAGMENT_OPERAND_BITS,
        _antihydra_keys.ANTIHYDRA_PAYLOAD_AUDIT_PROJECTION_FRAGMENT_STEPS,
        _resources_keys.PAYLOAD_AUDIT_CONTRACT_MEMBER_VISITS,
        _resources_keys.PAYLOAD_AUDIT_CONTRACT_DEPENDENCY_VISITS,
        _double_reverse_keys.DOUBLE_REVERSE_PAYLOAD_AUDIT_BOUNDARY_VISITS,
        _double_reverse_keys.DOUBLE_REVERSE_PAYLOAD_AUDIT_BOUNDARY_CLASSIFICATIONS,
    }
    if audit_payloads:
        # Occurrence binding validation reaches the ordinary identity validator.
        # Its bounded checks are charged audit work; they may not allocate or
        # publish anything (the mutation-version check below still enforces that).
        audit_counters.update(
            {
                _reverse_add_keys.REVERSE_FIELD_ACTION_SEMANTIC_IDENTITY_REQUESTS,
                _reverse_add_keys.REVERSE_FIELD_ACTION_SEMANTIC_IDENTITY_CACHE_HITS,
                _reverse_add_keys.REVERSE_FIELD_ACTION_IDENTITY_VALIDATION_RADIAL_BIT_WORK,
            }
        )
    if ledger.mutation_version != source_version or any(
        ledger.counters.get(key, 0) != snapshot.counters.get(key, 0)
        for key in ledger.counters.keys() | snapshot.counters.keys()
        if key not in audit_counters
    ):
        raise RuntimeError("execution resources changed during metric projection")
    snapshot = replace(snapshot, counters=dict(ledger.counters))
    execution_roots = tuple(ledger.iter_execution_roots())
    cache_histograms = tuple(
        cache_event_histograms(root.cache_metrics)
        for root in execution_roots
        if type(root) is TileArena and root.ledger is ledger
    )
    if (
        ledger.mutation_version != source_version
        or ledger.counters != snapshot.counters
    ):
        raise RuntimeError("execution resources changed during metric capture")
    inventory = snapshot.inventory
    cached_ownership = ledger.cached_ownership_audit(root_signature)
    ownership_is_current = type(cached_ownership) is OwnershipAudit
    if audit_payloads:
        ownership = audit_execution_ownership(ledger, fresh=False)
        ownership_is_current = True
    elif type(cached_ownership) is OwnershipAudit:
        ownership = cached_ownership
    else:
        ownership = OwnershipAudit(0, 0, ())
    # A zero-population scope is an accounting namespace, not a retained
    # container.  Require inventory and payload callbacks as soon as the owner
    # retains entries, nodes, or roots; do not mark an unused observation scope
    # incomplete merely because it has nothing to enumerate.
    unregistered = (
        sum(
            item.observed_entries is None
            and bool(item.entries or item.nodes or item.roots)
            for item in inventory
        )
        + ownership.unregistered_containers
    )
    unresolved_payloads = sum(
        not item.payloads_registered and bool(item.entries or item.nodes or item.roots)
        for item in inventory
    )
    unknown_nodes = sum(
        item.observed_nodes is None and item.nodes != 0 for item in inventory
    )
    mismatch = sum(item.accounting_delta or 0 for item in inventory)
    counters = snapshot.counters
    cache_levels: dict[str, int] = {}
    cache_spans: dict[str, int] = {}
    for levels, spans in cache_histograms:
        for cache_key, cache_value in levels.items():
            cache_levels[cache_key] = cache_levels.get(cache_key, 0) + cache_value
        for cache_key, cache_value in spans.items():
            cache_spans[cache_key] = cache_spans.get(cache_key, 0) + cache_value
    node_owners = {item.owner for item in inventory if item.observed_nodes}
    actual_records: list[object] = []
    for owner, container in ledger.iter_containers():
        if owner in node_owners:
            actual_records.extend(_container_payload_values(container))
    response_owners = {
        item.owner
        for item in inventory
        if normalize_payload_role(item.role) == "observation_memo"
    }
    response_scalars = sum(
        type(value) is PointResponse
        for owner, container in ledger.iter_containers()
        if owner in response_owners
        for value in _container_payload_values(container)
    )

    reverse_components: list[ReversePortFunction] = []
    reverse_sectors: list[ReverseCarrySectorTransfer] = []
    for root in execution_roots:
        if type(root) is not DiamondQuotientArena or root.ledger is not ledger:
            continue
        quotient_snapshot = root.audit_snapshot()
        for record in quotient_snapshot.nodes.values():
            seen: set[int] = set()
            for component in record.components.functions():
                if type(component) is ReversePortFunction and id(component) not in seen:
                    seen.add(id(component))
                    reverse_components.append(component)
            sectors = record.components.reverse_sectors
            if type(sectors) is ReverseCarrySectorTransfer:
                reverse_sectors.append(sectors)

    reverse_coefficient_slots = sum(
        {
            "constant": 1,
            "left-transfer": 5,
            "right-transfer": 2,
            "output": 8,
            "predicate": 0,
        }[component.kind]
        for component in reverse_components
    )
    reverse_limb_slots = sum(
        int(component.kind == "predicate") for component in reverse_components
    )
    reverse_sector_slots = sum(
        1
        + sum(
            len(sector.symbols)
            + sum(len(row) for row in sector.before)
            + sum(len(row) for row in sector.after)
            for sector in summary.sectors
        )
        for summary in reverse_sectors
    )
    unique_reverse_components = {
        id(component): component for component in reverse_components
    }
    unique_reverse_sectors = {id(summary): summary for summary in reverse_sectors}
    unique_reverse_coefficient_slots = sum(
        component.retained_coefficient_slots
        for component in unique_reverse_components.values()
    )
    unique_reverse_limb_slots = sum(
        component.retained_limb_slots
        for component in unique_reverse_components.values()
    )
    unique_reverse_sector_slots = sum(
        summary.retained_slots() for summary in unique_reverse_sectors.values()
    )
    quotient_arenas = tuple(
        root
        for root in execution_roots
        if type(root) is DiamondQuotientArena and root.ledger is ledger
    )
    quotient_records = sum(len(root.audit_snapshot().nodes) for root in quotient_arenas)

    def nodes_for(*roles: str) -> int:
        return sum(
            item.observed_nodes or 0
            for item in inventory
            if normalize_payload_role(item.role) in roles
        )

    def entries_for(*roles: str) -> int:
        return sum(
            item.observed_entries or 0
            for item in inventory
            if normalize_payload_role(item.role) in roles
        )

    partition = observed_node_partition(inventory)
    source_nodes = partition["source_payload_nodes"]
    program_nodes = partition["temporal_program_nodes"]
    canonical_nodes = partition["canonical_transfer_nodes"]
    binding_nodes = partition["spatial_binding_nodes"]
    finite_states = partition["finite_port_state_nodes"]
    endpoint_nodes = partition["exact_endpoint_nodes"]
    other_nodes = partition["other_retained_nodes"]
    interface_records = (
        quotient_records if quotient_arenas else nodes_for("diamond_quotient")
    ) + nodes_for("higher_local_interface")
    observed_entries = sum(item.observed_entries or 0 for item in inventory)
    source_owners = {
        item.owner
        for item in inventory
        if normalize_payload_role(item.role) == "exact_source"
    }
    source_objects: set[int] = set()
    source_seen: set[int] = set()
    pending_sources = [
        container
        for owner, container in ledger.iter_containers()
        if owner in source_owners
    ]
    while pending_sources:
        value = pending_sources.pop()
        if id(value) in source_seen:
            continue
        source_seen.add(id(value))
        if type(value) is ExactSource:
            source_objects.add(id(value))
        elif (mapping := object_mapping(value)) is not None:
            pending_sources.extend(item for _, item in audit_mapping_items(mapping))
        elif isinstance(value, Sequence) and not isinstance(value, (str, bytes)):
            pending_sources.extend(cast(Sequence[object], value))
    from number_compiler.hashlife.interfaces.semantic_structures import StructureArena

    actual_stores = dict(ledger.iter_containers())
    tile_memo_items: list[tuple[object, object]] = []
    for item in inventory:
        tile_store = actual_stores.get(item.owner)
        tile_mapping = object_mapping(tile_store)
        if (
            normalize_payload_role(item.role) == "completed_result_memo"
            and tile_mapping is not None
        ):
            tile_memo_items.extend(audit_mapping_items(tile_mapping))
    boundary_tile_references: list[TileID] = []
    boundary_tile_views: list[BoundaryTileView] = []

    def add_boundary_operands(operands: BoundaryTileOperands) -> None:
        if type(operands) is not BoundaryTileOperands:
            return
        for view in (operands.left, operands.right):
            if view is not None:
                boundary_tile_views.append(view)
                boundary_tile_references.append(view.tile)

    for key, value in tile_memo_items:
        if type(key) in (
            PoweredResultKey,
            PoweredInterfaceKey,
            FusedInterfaceKey,
            CausalInterfaceKey,
        ):
            execution_key = cast(
                PoweredResultKey
                | PoweredInterfaceKey
                | FusedInterfaceKey
                | CausalInterfaceKey,
                key,
            )
            add_boundary_operands(execution_key.boundaries)
            if type(execution_key) is FusedInterfaceKey:
                add_boundary_operands(execution_key.consumer_boundaries)
            if (
                type(execution_key) is PoweredResultKey
                and execution_key.fusion is not None
            ):
                add_boundary_operands(execution_key.fusion.producer.boundaries)
                add_boundary_operands(execution_key.fusion.consumer.boundaries)
            if (
                type(execution_key) is CausalInterfaceKey
                and execution_key.fusion is not None
            ):
                add_boundary_operands(execution_key.fusion.producer.boundaries)
                add_boundary_operands(execution_key.fusion.consumer.boundaries)
        if type(value) is CompletedResult:
            add_boundary_operands(value.outgoing_boundaries)
            if value.fusion is not None:
                add_boundary_operands(value.fusion.producer.boundaries)
                add_boundary_operands(value.fusion.consumer.boundaries)
    leased_boundary_views: list[BoundaryTileView] = []
    for root in execution_roots:
        if type(root) is not CompletedResultArena or root.ledger is not ledger:
            continue
        result_snapshot = root.audit_snapshot()
        for view, count in result_snapshot.operand_records.items():
            if type(view) is BoundaryTileView and type(count) is int and count > 0:
                leased_boundary_views.extend((view,) * count)
    retained_boundary_views = set(boundary_tile_views)
    retained_boundary_views.update(leased_boundary_views)
    declaration_entries = 0
    for root in execution_roots:
        if type(root) is StructureArena and root.ledger is ledger:
            declaration_snapshot = root.declaration_audit_snapshot()
            if (
                actual_stores.get(declaration_snapshot.owner)
                is declaration_snapshot.container
            ):
                declaration_entries += len(declaration_snapshot.container)
    report = LedgerMetrics(
        semantic_structure_declaration_cache_entries=declaration_entries,
        # Certification of an issued production application is performed by
        # collect_projection_metrics from the live tile stack. A bare ledger
        # cannot self-attest by retaining a retired executor object.
        bimachine_composition_certified=0,
        cache_slots=observed_entries,
        exact_source_occurrences=len(source_objects),
        spatial_occurrence_bindings=sum(
            item.observed_entries or 0
            for item in inventory
            if normalize_payload_role(item.role)
            in (
                "spatial_binding",
                "lazy_field",
                "spatial_parent_memo",
                "diamond_memo",
                "macro_transfer_memo",
                "primitive_spatial_memo",
            )
        ),
        spatial_binding_nodes=binding_nodes,
        canonical_transfer_nodes=canonical_nodes,
        spatial_action_program_nodes=partition["spatial_action_program_nodes"],
        # These are disjoint, role-declared syntax populations within the
        # broader spatial-action partition.  Derive them from the captured
        # inventory rather than importing a retired executor to inspect its
        # private record classes.
        context_program_nodes=nodes_for("context_program"),
        macro_transfer_action_nodes=nodes_for("macro_transfer_program"),
        boundary_expression_program_nodes=nodes_for("boundary_expression_program"),
        unary_function_cache_entries=entries_for("unary_function_memo"),
        image_action_nodes=partition["image_action_nodes"],
        field_image_nodes=nodes_for("field_image"),
        field_interface_nodes=interface_records,
        diamond_cell_nodes=partition["diamond_cell_nodes"],
        primitive_kernel_nodes=sum(
            type(value) is PrimitiveKernel for value in actual_records
        ),
        finite_expression_nodes=sum(
            type(value) is FiniteExpression for value in actual_records
        ),
        temporal_program_nodes=program_nodes,
        finite_port_state_nodes=finite_states,
        other_retained_nodes=other_nodes,
        resource_ledger_entries=snapshot.entries,
        resource_ledger_nodes=snapshot.nodes,
        resource_peak_entries=snapshot.peak_entries,
        resource_peak_nodes=snapshot.peak_nodes,
        resource_observed_entries=sum(item.observed_entries or 0 for item in inventory),
        resource_observed_nodes=sum(item.observed_nodes or 0 for item in inventory),
        resource_unregistered_containers=unregistered,
        resource_unregistered_payload_resolvers=unresolved_payloads,
        resource_accounting_mismatch=mismatch,
        resource_inventory=inventory,
        resource_work_counters=counters,
        resource_workspace_peaks={
            name: value
            for name, value in counters.items()
            if name.endswith("_peak") or "_peak_" in name
        },
        finite_port_applications=counters.get(
            _functions_keys.FINITE_PORT_APPLICATIONS, 0
        ),
        finite_port_decision_visits=counters.get(
            _functions_keys.FINITE_PORT_DECISION_VISITS, 0
        ),
        reverse_carry_function_classifications=counters.get(
            "reverse_carry_function_classifications", 0
        ),
        representation_boundary_complete=int(
            audit_is_current
            and ownership_is_current
            and not (
                unregistered
                or unresolved_payloads
                or unknown_nodes
                or mismatch
                or audit.unknown_payloads
                or audit.forbidden_future_payloads
                or audit.unbounded_future_integers
            )
        ),
        source_payload_nodes=source_nodes,
        action_program_nodes=program_nodes,
        compiler_program_nodes=nodes_for("compiled_action_program"),
        application_program_nodes=nodes_for(
            "action_program", "symbolic_offset_program", "temporal_action"
        ),
        transfer_summary_nodes=canonical_nodes,
        exact_endpoint_nodes=endpoint_nodes,
        retained_point_response_scalars=response_scalars,
        lowering_cache_entries=sum(
            item.entries
            for item in inventory
            if normalize_payload_role(item.role) in ("explicit_lowering", "lowering")
        ),
        forbidden_future_payloads=audit.forbidden_future_payloads
        if audit_is_current
        else None,
        retained_unbounded_future_integers=audit.unbounded_future_integers
        if audit_is_current
        else None,
        resource_audit_unknown_payloads=audit.unknown_payloads
        if audit_is_current
        else None,
        resource_audit_complete=int(
            audit_is_current
            and ownership_is_current
            and not (
                unregistered
                or unresolved_payloads
                or unknown_nodes
                or mismatch
                or audit.unknown_payloads
            )
        ),
        collatz_mul3_summary_requests=counters.get("collatz_mul3_summary_requests", 0),
        collatz_mul3_summary_cache_hits=counters.get(
            "collatz_mul3_summary_cache_hits", 0
        ),
        collatz_mul3_summary_evaluations=counters.get(
            "collatz_mul3_summary_evaluations", 0
        ),
        joint_interval_composition_requests=counters.get(
            "joint_interval_composition_requests", 0
        ),
        joint_interval_composition_cache_hits=counters.get(
            "joint_interval_composition_cache_hits", 0
        ),
        joint_interval_composition_evaluations=counters.get(
            "joint_interval_composition_evaluations", 0
        ),
        interval_literal_requests=counters.get("interval_literal_requests", 0),
        interval_literal_cache_hits=counters.get("interval_literal_cache_hits", 0),
        interval_literal_evaluations=counters.get("interval_literal_evaluations", 0),
        interval_reflection_requests=counters.get("interval_reflection_requests", 0),
        interval_reflection_cache_hits=counters.get(
            "interval_reflection_cache_hits", 0
        ),
        interval_reflection_identity_hits=counters.get(
            "interval_reflection_identity_hits", 0
        ),
        interval_reflection_evaluations=counters.get(
            "interval_reflection_evaluations", 0
        ),
        interval_effect_intern_hits=counters.get("interval_effect_intern_hits", 0),
        interval_effect_intern_misses=counters.get("interval_effect_intern_misses", 0),
        reverse_summary_lookup_requests=counters.get(
            "reverse_summary_lookup_requests", 0
        ),
        reverse_summary_lookup_hits=counters.get("reverse_summary_lookup_hits", 0),
        reverse_summary_lookup_misses=counters.get("reverse_summary_lookup_misses", 0),
        reverse_summary_reflection_hits=counters.get(
            "reverse_summary_reflection_hits", 0
        ),
        composition_requests=counters.get(_shared_keys.COMPOSITION_REQUESTS, 0),
        composition_cache_hits=counters.get(_shared_keys.COMPOSITION_CACHE_HITS, 0),
        composition_evaluations=counters.get(_shared_keys.COMPOSITION_EVALUATIONS, 0),
        retained_composition_entries=sum(
            item.composition_entries for item in inventory
        ),
        summary_evaluations=counters.get("summary_evaluations", 0),
        summary_cache_hits=counters.get("summary_cache_hits", 0),
        symbolic_port_queries=counters.get("symbolic_port_queries", 0),
        symbolic_maximum_port_bits=counters.get("symbolic_maximum_port_bits", 0),
        bounded_limb_operations=counters.get(
            _resources_keys.BOUNDED_LIMB_OPERATIONS, 0
        ),
        maximum_arithmetic_bits=counters.get(
            _resources_keys.MAXIMUM_ARITHMETIC_BITS, 0
        ),
        unbounded_arithmetic_observations=counters.get(
            _resources_keys.UNBOUNDED_ARITHMETIC_OBSERVATIONS, 0
        ),
        endpoint_lowering_requests=counters.get(
            _projection_keys.ENDPOINT_LOWERING_REQUESTS, 0
        ),
        explicitly_lowered_digits=counters.get(
            _projection_keys.EXPLICITLY_LOWERED_DIGITS, 0
        ),
        explicitly_materialized_endpoints=counters.get(
            _projection_keys.EXPLICITLY_MATERIALIZED_ENDPOINTS, 0
        ),
    )
    report = replace(
        report,
        temporal_diagnostics=collect_temporal_diagnostics(
            counters,
            entries=snapshot.entries,
            nodes=snapshot.nodes,
            peak_entries=snapshot.peak_entries,
            peak_nodes=snapshot.peak_nodes,
            audit_complete=bool(report.resource_audit_complete),
            accounting_mismatch=(
                report.resource_accounting_mismatch
                if report.resource_audit_complete
                else None
            ),
        ),
    )
    projected = replace_metric(
        report,
        {
            **partition,
            # The quotient owner's retained-node category includes canonical
            # records and their inline bounded arithmetic storage.  Keep that
            # independently observed charge in the node partition; the
            # interface population below counts canonical records only.
            **{name: counters.get(name, 0) for name in QUOTIENT_WORK_COUNTERS},
            **{name: counters.get(name, 0) for name in DIAMOND_WORK_COUNTERS},
            **schema7_work_values(counters),
            # Semantic outcomes are evidence of successful reuse, not
            # executed-work units.
            **{name: counters.get(name, 0) for name in SEMANTIC_OUTCOME_COUNTERS},
            **{
                item.name: counters[item.name]
                for item in fields(report)
                if item.name in SEMANTIC_ADAPTER_WORK_COUNTERS and item.name in counters
            },
            **schema7_inventory_values(inventory),
            "local_interface_nodes": interface_records,
            "causal_geometry_nodes": nodes_for("causal_geometry"),
            "right_reset_certificate_nodes": nodes_for("right_reset_certificate"),
            "finite_cycle_certificate_nodes": nodes_for("finite_cycle_certificate"),
            "cache_events_by_spatial_level": cache_levels,
            "cache_events_by_temporal_span": cache_spans,
            _interfaces_keys.PRIMITIVE_BEHAVIORAL_CLASS_POPULATION: sum(
                quotient.left_count + quotient.right_count
                for root in execution_roots
                if type(root) is DiamondKernelArena and root.ledger is ledger
                for quotient in root.behavioral_quotients.values()
            ),
            "completed_result_entries": sum(
                type(value) is CompletedResult for _, value in tile_memo_items
            ),
            "normalized_region_entries": sum(
                type(key) is NormalizedRegionKey
                and type(value) is NormalizedRegionResult
                for key, value in tile_memo_items
            ),
            "boundary_tile_operand_references": len(retained_boundary_views),
            "boundary_tile_unique_live": len(
                {view.tile for view in retained_boundary_views}
            ),
            "boundary_tile_operand_extent_total": sum(
                view.relative_extent for view in retained_boundary_views
            ),
            "boundary_tile_operand_source_offset_total": sum(
                view.source_offset for view in retained_boundary_views
            ),
            "boundary_tile_memo_operand_references": len(boundary_tile_views),
            "boundary_tile_leased_operand_references": len(leased_boundary_views),
            "boundary_tile_leased_operand_unique_live": len(
                {view.tile for view in leased_boundary_views}
            ),
            "boundary_tile_leases": sum(
                root.audit_snapshot().boundary_lease_count
                for root in execution_roots
                if type(root) is CompletedResultArena and root.ledger is ledger
            ),
            "tile_mirror_relation_entries": sum(
                sum(
                    type(key) is tuple
                    and len(key) == 5
                    and type(key[1]) is int
                    and key == root.mirror_key(key[1])
                    for key in root.audit_snapshot().keys
                )
                for root in execution_roots
                if type(root) is TileArena and root.ledger is ledger
            ),
            "pinned_completed_roots": sum(
                has_live_completed_root(root) for root in execution_roots
            ),
            "powered_interface_entries": sum(
                type(key) is PoweredInterfaceKey and type(value) is LocalInterfaceID
                for key, value in tile_memo_items
            ),
            "spatial_interface_composition_entries": sum(
                type(key) is SpatialInterfaceKey and type(value) is LocalInterfaceID
                for key, value in tile_memo_items
            ),
            "fused_interface_entries": sum(
                type(key) is FusedInterfaceKey and type(value) is LocalInterfaceID
                for key, value in tile_memo_items
            ),
            **{
                name: sum(
                    item.observed_entries or 0
                    for item in inventory
                    if normalize_payload_role(item.role) == role
                )
                for name, role in DIAMOND_MEMO_ROLES
            },
            "algebraic_instrumentation_complete": int(
                set(ALGEBRAIC_FIELD_WORK_COUNTERS) <= counters.keys()
            ),
            "canonical_parent_identity_entries": sum(
                record.left is not None and record.right is not None
                for root in execution_roots
                if type(root) is TileArena and root.ledger is ledger
                for record in root.audit_snapshot().nodes.values()
            ),
            "reverse_frobenius_retained_component_nodes": sum(
                retained_action_nodes(record.reverse_frobenius) - 1
                for root in execution_roots
                if type(root) is PrimitiveTileKernelAdapter and root.ledger is ledger
                for record in root.audit_snapshot().actions.values()
                if record.reverse_frobenius is not None
            ),
            "reverse_port_retained_coefficient_slots": reverse_coefficient_slots,
            "reverse_port_retained_limb_slots": reverse_limb_slots,
            "reverse_sector_retained_slots": reverse_sector_slots,
            "reverse_port_unique_live_function_objects": len(unique_reverse_components),
            "reverse_port_unique_live_coefficient_slots": (
                unique_reverse_coefficient_slots
            ),
            "reverse_port_unique_live_limb_slots": unique_reverse_limb_slots,
            "reverse_sector_unique_live_objects": len(unique_reverse_sectors),
            "reverse_sector_unique_live_slots": unique_reverse_sector_slots,
            "exact_microblock_entries": sum(
                item.observed_entries or 0
                for item in inventory
                if normalize_payload_role(item.role) == "exact_microblock"
            ),
        },
    )
    if (
        ledger.mutation_version != source_version
        or ledger.counters != snapshot.counters
    ):
        raise RuntimeError("execution resources changed during metric projection")
    return projected


def ledger_metric_values(ledger: ResourceLedger) -> dict[str, object]:
    """Keyword fields for dataclasses.replace without flattening typed roots."""
    metrics = collect_ledger_metrics(ledger)
    return {item.name: getattr(metrics, item.name) for item in fields(metrics)}


def ledger_fields_from(metrics: LedgerMetrics) -> dict[str, object]:
    """Forward schema fields through public metric records without recomputing."""
    return {item.name: getattr(metrics, item.name) for item in fields(LedgerMetrics)}


def retained_cache_partition(report: LedgerMetrics) -> tuple[int, int]:
    """Return the compiler and original-source portions of the ledger."""
    compiler_entries = source_entries = 0
    for item in report.resource_inventory:
        role = normalize_payload_role(item.role)
        if role in ("compiled_action_program", "compiled_action_interner"):
            compiler_entries += item.entries
        elif role == "exact_source":
            source_entries += item.entries
    return compiler_entries, source_entries


def collect_unindexed_metrics(ledger: ResourceLedger) -> UnindexedMetrics:
    """Collect a read-only metric snapshot for unindexed terms.

    Call :func:`collect_ledger_metrics` directly when a payload and ownership
    audit is required. Runtime reporting must not run those deep audits.
    """
    from number_compiler.resources.unindexed_metrics import UnindexedMetrics

    report = collect_ledger_metrics(ledger, audit_payloads=False)
    values = ledger_fields_from(report)
    compiler_entries, source_entries = retained_cache_partition(report)
    execution_nodes = report.resource_ledger_nodes - report.source_payload_nodes
    values.update(
        resource_accounting_mismatch=(
            report.resource_accounting_mismatch
            if report.resource_audit_complete
            else None
        ),
        point_queries=report.resource_work_counters.get(
            _shared_keys.TEMPORAL_POINT_REQUESTS, 0
        ),
        retained_execution_nodes=execution_nodes,
        compiler_retained_execution_nodes=report.compiler_program_nodes,
        query_retained_execution_nodes=execution_nodes - report.compiler_program_nodes,
        compiler_retained_cache_entries=compiler_entries,
        query_retained_cache_entries=(
            report.resource_ledger_entries - compiler_entries - source_entries
        ),
        source_index_cache_entries=source_entries,
        retained_cache_entries=report.resource_ledger_entries,
        budgeted_cache_entries=report.resource_ledger_entries,
        total_hashlife_retained_entries=report.cache_slots,
        direct_powered_point_queries=report.resource_work_counters.get(
            _collatz_keys.DIRECT_POWERED_POINT_QUERIES, 0
        ),
    )
    return replace_metric(UnindexedMetrics(), values)
