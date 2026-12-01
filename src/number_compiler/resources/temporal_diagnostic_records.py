"""Immutable schema-eight temporal observation records."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field

from number_compiler.resources.cellular_diagnostics import CellularTemporalWork
from number_compiler.resources.metric_keys import comma as _comma_keys
from number_compiler.resources.reuse_diagnostics import (
    CompleteActionReuse,
    TemporalReuseLane,
)
from number_compiler.resources.reuse_diagnostics import (
    measured_count as _count,
)

METRICS_SCHEMA_VERSION = 8


@dataclass(frozen=True, slots=True)
class TemporalConstruction:
    """Scheduler work; composite application is not source-discovery work."""

    postorder_frames: int | None = None
    primitive_applications: int | None = None
    chronological_compositions: int | None = None
    composite_applications: int | None = None
    demanded_composite_applications: int | None = None
    source_image_publications: int | None = None
    source_image_adapter_registrations: int | None = None
    arithmetic_result_publications: int | None = None
    bootstrap_admission_steps: int | None = None
    reverse_pair_steps: int | None = None
    reverse_pair_sections: int | None = None
    reverse_successor_rows: int | None = None
    reverse_successor_bootstrap_rows: int | None = None
    reverse_successor_spatial_bits: int | None = None
    reverse_successor_pair_symbols: int | None = None
    reverse_successor_event_symbols: int | None = None
    reverse_successor_transport_updates: int | None = None
    reverse_finite_work: tuple[tuple[str, int], ...] | None = None
    five_reverse_work: tuple[tuple[str, int], ...] | None = None
    native_reverse_work: tuple[tuple[str, int], ...] | None = None
    packed_diagonal_work: tuple[tuple[str, int], ...] | None = None


@dataclass(frozen=True, slots=True)
class TemporalStreamDemand:
    """Output emission measurements, kept distinct from jump construction."""

    requests: int | None = None
    node_visits: int | None = None
    emitted: int | None = None
    boundary_evaluations: int | None = None
    frame_peak: int | None = None
    cancellations: int | None = None
    failures: int | None = None


@dataclass(frozen=True, slots=True)
class TemporalRenderingWork:
    """Complete CLI text rendering, separate from internal native digit streams."""

    requests: int | None = None
    emitted_digits: int | None = None
    failures: int | None = None
    integer_conversion_operand_bits: int | None = None


@dataclass(frozen=True, slots=True)
class TemporalDemand:
    """Term query counts; absent exact counters are not inferred from output."""

    point_requests: int | None = None
    length_requests: int | None = None


@dataclass(frozen=True, slots=True)
class TemporalObservations:
    """Family observation and forbidden replay work, in original units."""

    collatz_two_sided_cylinder_constructions: int | None = None
    collatz_two_sided_cylinder_operand_bits: int | None = None
    collatz_radix6_coverage_evaluations: int | None = None
    collatz_radix6_coverage_operand_bits: int | None = None
    arithmetic_returns: int | None = None
    arithmetic_result_validation_blocks: int | None = None
    arithmetic_result_validation_reconstructions: int | None = None
    arithmetic_result_validation_operand_bits: int | None = None
    mahler_source_composed_image_reads: int | None = None
    mahler_associated_action_demands: int | None = None
    mahler_root_shell_projections: int | None = None
    mahler_root_shell_operand_bits: int | None = None
    mahler_center_matrix_demands: int | None = None
    mahler_center_matrix_physical_steps: int | None = None
    mahler_center_matrix_candidate_transitions: int | None = None
    mahler_center_matrix_sparse_edge_visits: int | None = None
    mahler_center_matrix_row_materializations: int | None = None
    mahler_center_matrix_dense_products: int | None = None
    mahler_center_matrix_sparse_products: int | None = None
    physical_roof_evaluations: int | None = None
    antihydra_factor_gcd_queries: int | None = None
    antihydra_tape_projection_cells: int | None = None
    antihydra_tape_hasse_terms: int | None = None
    antihydra_directional_polynomial_samples: int | None = None
    query_observer_reuses: int | None = None
    higher_concrete_operation_evaluations: int | None = None
    higher_action_continuation_requests: int | None = None
    reverse_recursive_pair_width_cache_hits: int | None = None
    reverse_recursive_pair_width_cache_misses: int | None = None
    reverse_recursive_pair_width_publications: int | None = None
    reverse_recursive_pair_width_descents: int | None = None
    reverse_recursive_pair_width_failures: int | None = None
    reverse_q19_temporal_ring_constraint_cells: int | None = None
    reverse_q19_temporal_ring_propagation_rounds: int | None = None
    reverse_q19_temporal_ring_output_lane_visits: int | None = None
    reverse_q19_temporal_ring_failures: int | None = None
    reverse_accumulator99_bootstrap_digit_steps: int | None = None
    reverse_accumulator99_bootstrap_operand_bits: int | None = None
    reverse_accumulator99_bootstrap_failed_work: int | None = None
    reverse_laurent_cache_hits: int | None = None
    reverse_laurent_cache_misses: int | None = None
    reverse_laurent_cache_publication_failures: int | None = None
    reverse_laurent_failed_work: int | None = None
    reverse_laurent_operand_bits: int | None = None
    reverse_laurent_paired_blocks: int | None = None
    reverse_laurent_run_record_visits: int | None = None
    reverse_laurent_source_ticks: int | None = None
    reverse_laurent_native_ticks: int | None = None
    reverse_laurent_native_digit_visits: int | None = None
    reverse_quotient_work: tuple[tuple[str, int], ...] | None = None
    collatz_sparse_carry_work: tuple[tuple[str, int], ...] | None = None
    reverse_center11_work: tuple[tuple[str, int], ...] | None = None
    double_reverse_source_word_fold_node_visits: int | None = None
    double_reverse_source_word_fold_operand_bits: int | None = None
    double_reverse_source_word_fold_operations: int | None = None
    reverse_q19_inward_symmetric_filter_value_visits: int | None = None
    reverse_q19_directed_diagonal_inlet_visits: int | None = None
    reverse_q19_border_width_power_requests: int | None = None
    reverse_q19_border_width_power_refusals: int | None = None
    reverse_q19_border_width_state_visits: int | None = None
    reverse_q19_border_width_states: int | None = None
    reverse_q19_border_width_edges: int | None = None
    reverse_q19_border_width_composition_pairs: int | None = None
    reverse_q19_border_width_relation_cells: int | None = None
    double_reverse_birth_layer_source_port_reads: int | None = None
    double_reverse_birth_layer_strip_steps: int | None = None
    double_reverse_birth_layer_model_states: int | None = None
    double_reverse_birth_layer_induction_rows: int | None = None
    double_reverse_birth_layer_period_comparisons: int | None = None
    double_reverse_birth_layer_publications: int | None = None
    double_reverse_birth_layer_refusals: int | None = None
    double_reverse_open_ring_source_ports: int | None = None
    double_reverse_open_ring_window_publications: int | None = None
    double_reverse_open_ring_moore_publications: int | None = None
    double_reverse_open_ring_guard_refusals: int | None = None


@dataclass(frozen=True, slots=True)
class TemporalGrowthReadout:
    """Demanded homogeneous arithmetic, never endpoint-growth work."""

    work: int | None = None
    operand_bits: int | None = None
    precision_bits: int | None = None
    refinements: int | None = None
    exact_rational_cases: int | None = None
    bounded_exact_ratio_cases: int | None = None
    identity_shortcuts: int | None = None
    log_constant_hits: int | None = None
    cf_requests: int | None = None
    cf_budget_refusals: int | None = None
    order_hits: int | None = None
    budget_refusals: int | None = None


@dataclass(frozen=True, slots=True)
class TemporalFamilyWork:
    """One arithmetic owner's finite source-discovery measurements."""

    counter_prefix: str
    action_requests: int | None
    action_hits: int | None
    action_misses: int | None
    action_publications: int
    macro_requests: int | None
    bounded_base_steps: int | None
    macro_compositions: int | None
    operand_bits: tuple[tuple[str, int], ...]
    transient_leaf_steps: int | None = None
    balanced_effect_compositions: int | None = None
    balanced_macro_compositions: int | None = None
    saturated_support_publications: int | None = None
    composite_cutover_chunks: int | None = None
    composite_cutover_publications: int | None = None
    balanced_effect_memo_lookups: int | None = None
    balanced_effect_memo_hits: int | None = None
    balanced_effect_memo_misses: int | None = None
    balanced_effect_memo_publications: int | None = None
    balanced_effect_memo_evictions: int | None = None
    finite_block_lookups: int | None = None
    finite_block_hits: int | None = None
    finite_block_misses: int | None = None
    finite_block_publications: int | None = None
    finite_block_evictions: int | None = None
    finite_block_cold_atoms: int | None = None
    finite_block_cold_steps: int | None = None
    run_actions: int | None = None
    zero_run_pumps: int | None = None
    one_run_pumps: int | None = None
    cycle_pumps: int | None = None
    represented_cycle_repetitions: int | None = None
    run_contraction_publications: int | None = None
    run_routes: int | None = None
    balanced_routes: int | None = None
    punctured_event_actions: int | None = None
    punctured_event_symbols: int | None = None
    guarded_template_lookups: int | None = None
    guarded_template_hits: int | None = None
    guarded_template_misses: int | None = None
    guarded_template_publications: int | None = None
    guarded_template_bypasses: int | None = None
    guarded_prefix_macro_requests: int | None = None
    guarded_prefix_root_candidates: int | None = None
    guarded_prefix_global_root_candidates: int | None = None
    guarded_prefix_slice_candidates: int | None = None
    guarded_prefix_action_operand_bits: int | None = None
    guarded_prefix_source_operand_bits: int | None = None
    guarded_prefix_publications: int | None = None
    guarded_prefix_budget_bypasses: int | None = None
    root_checkpoint_work: tuple[tuple[str, int], ...] = field(default=(), kw_only=True)
    border_return_work: tuple[tuple[str, int], ...] = field(default=(), kw_only=True)
    odd_macro_work: tuple[tuple[str, int], ...] | None = field(
        default=None, kw_only=True
    )
    weighted_carry_work: tuple[tuple[str, int], ...] | None = field(
        default=None, kw_only=True
    )
    diagonal_work: tuple[tuple[str, int], ...] | None = field(
        default=None, kw_only=True
    )
    diagonal_source_window_work: tuple[tuple[str, int], ...] | None = field(
        default=None, kw_only=True
    )
    mixed_clock_work: tuple[tuple[str, int], ...] | None = field(
        default=None, kw_only=True
    )
    conditional_scheduler_work: tuple[tuple[str, int], ...] | None = field(
        default=None, kw_only=True
    )


@dataclass(frozen=True, slots=True)
class TemporalCommaWork:
    """Guarded comma construction; represented cycles are not executed work."""

    operations: int | None = None
    binary_compositions: int | None = None
    transfer_constructions: int | None = None
    transfer_phase_terms: int | None = None
    cycle_rule_evaluations: int | None = None
    child_candidate_checks: int | None = None
    seam_predicate_check_bound: int | None = None
    operand_bits: int | None = None
    represented_phase_cycles: int | None = None
    powered_image_applications: int | None = None
    represented_transitions: int | None = None
    evaluated_transitions: int | None = None
    seam_steps: int | None = None
    relative_guard_checks: int | None = None
    relative_cycle_rebindings: int | None = None
    boundary_template_hits: int | None = None
    boundary_template_misses: int | None = None
    boundary_template_publications: int | None = None
    boundary_template_retained_nodes: int | None = None
    boundary_seal_checks: int | None = None
    boundary_explicit_audit_component_checks: int | None = None
    boundary_explicit_audit_operand_bits: int | None = None
    boundary_seal_retained_slots: int | None = None
    boundary_seal_retained_integer_bits: int | None = None
    boundary_prefix_applications: int | None = None
    boundary_represented_transitions: int | None = None
    stream_requests: int | None = None
    stream_emitted_digits: int | None = None
    stream_workspace_peak_slots: int | None = None
    stream_workspace_peak_integer_bits: int | None = None
    certificate_operations: int | None = None
    certificate_sector_entries: int | None = None
    certificate_boundary_classifications: int | None = None
    certificate_candidate_digit_trials: int | None = None
    certificate_operand_bits: int | None = None
    certificate_read_bytes: int | None = None
    certificate_uncompressed_bytes: int | None = None
    certificate_frontier_peak: int | None = None
    certificate_local_hits: int | None = None
    certificate_cache_hits: int | None = None
    certificate_cache_misses: int | None = None
    certificate_cache_bypasses: int | None = None
    certificate_cache_publications: int | None = None
    budget_refusals: int | None = None
    certificate_budget_refusals: int | None = None
    index_read_bytes: int | None = None
    index_block_read_bytes: int | None = None
    index_shared_block_hits: int | None = None
    index_cycle_decodes: int | None = None
    index_prefix_decodes: int | None = None
    index_round_hits: int | None = None
    index_round_decodes: int | None = None
    writer_completions: int | None = None
    resolved_value_hits: int | None = None

    @classmethod
    def from_counters(cls, counters: Mapping[str, int]) -> TemporalCommaWork:
        return cls(
            operations=_count(counters, _comma_keys.COMMA_WORK),
            binary_compositions=_count(counters, "comma_binary_composition_work"),
            transfer_constructions=_count(
                counters, _comma_keys.COMMA_TRANSFER_CONSTRUCTIONS
            ),
            transfer_phase_terms=_count(
                counters, _comma_keys.COMMA_TRANSFER_PHASE_TERMS
            ),
            cycle_rule_evaluations=_count(
                counters, _comma_keys.COMMA_CYCLE_RULE_EVALUATIONS
            ),
            child_candidate_checks=_count(
                counters, _comma_keys.COMMA_CHILD_CANDIDATE_CHECKS
            ),
            seam_predicate_check_bound=_count(
                counters, _comma_keys.COMMA_SEAM_PREDICATE_CHECKS
            ),
            operand_bits=_count(counters, _comma_keys.COMMA_OPERAND_BIT_WORK),
            represented_phase_cycles=_count(counters, _comma_keys.COMMA_PHASE_CYCLES),
            powered_image_applications=_count(
                counters, _comma_keys.COMMA_POWERED_IMAGE_APPLICATIONS
            ),
            represented_transitions=_count(
                counters, _comma_keys.COMMA_REPRESENTED_TRANSITIONS
            ),
            evaluated_transitions=_count(
                counters, _comma_keys.COMMA_EVALUATED_TRANSITIONS
            ),
            seam_steps=_count(counters, _comma_keys.COMMA_SCALAR_SEAM_STEPS),
            relative_guard_checks=_count(
                counters, _comma_keys.COMMA_RELATIVE_GUARD_CHECKS
            ),
            relative_cycle_rebindings=_count(
                counters, _comma_keys.COMMA_RELATIVE_CYCLE_REBINDINGS
            ),
            boundary_template_hits=_count(
                counters, _comma_keys.COMMA_BOUNDARY_TEMPLATE_HITS
            ),
            boundary_template_misses=_count(
                counters, _comma_keys.COMMA_BOUNDARY_TEMPLATE_MISSES
            ),
            boundary_template_publications=_count(
                counters, _comma_keys.COMMA_BOUNDARY_TEMPLATE_PUBLICATIONS
            ),
            boundary_template_retained_nodes=_count(
                counters, _comma_keys.COMMA_BOUNDARY_TEMPLATE_RETAINED_NODES
            ),
            boundary_seal_checks=_count(
                counters, _comma_keys.COMMA_BOUNDARY_SEAL_CHECKS
            ),
            boundary_explicit_audit_component_checks=_count(
                counters, _comma_keys.COMMA_BOUNDARY_EXPLICIT_AUDIT_COMPONENT_CHECKS
            ),
            boundary_explicit_audit_operand_bits=_count(
                counters, _comma_keys.COMMA_BOUNDARY_EXPLICIT_AUDIT_OPERAND_BITS
            ),
            boundary_seal_retained_slots=_count(
                counters, _comma_keys.COMMA_BOUNDARY_SEAL_RETAINED_SLOTS
            ),
            boundary_seal_retained_integer_bits=_count(
                counters, _comma_keys.COMMA_BOUNDARY_SEAL_RETAINED_INTEGER_BITS
            ),
            boundary_prefix_applications=_count(
                counters, _comma_keys.COMMA_BOUNDARY_PREFIX_APPLICATIONS
            ),
            boundary_represented_transitions=_count(
                counters, _comma_keys.COMMA_BOUNDARY_REPRESENTED_TRANSITIONS
            ),
            stream_requests=_count(counters, "comma_stream_requests"),
            stream_emitted_digits=_count(counters, "comma_stream_emitted_digits"),
            stream_workspace_peak_slots=_count(
                counters, "comma_stream_workspace_peak_slots"
            ),
            stream_workspace_peak_integer_bits=_count(
                counters, "comma_stream_workspace_peak_integer_bits"
            ),
            certificate_operations=_count(counters, _comma_keys.COMMA_CERTIFICATE_WORK),
            certificate_sector_entries=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_SECTOR_ENTRIES
            ),
            certificate_boundary_classifications=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_BOUNDARY_CLASSIFICATIONS
            ),
            certificate_candidate_digit_trials=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_CANDIDATE_DIGIT_TRIALS
            ),
            certificate_operand_bits=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_OPERAND_BIT_WORK
            ),
            certificate_read_bytes=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_READ_BYTES
            ),
            certificate_uncompressed_bytes=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_UNCOMPRESSED_BYTES
            ),
            certificate_frontier_peak=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_FRONTIER_PEAK
            ),
            certificate_local_hits=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_LOCAL_HITS
            ),
            certificate_cache_hits=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_CACHE_HITS
            ),
            certificate_cache_misses=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_CACHE_MISSES
            ),
            certificate_cache_bypasses=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_CACHE_BYPASSES
            ),
            certificate_cache_publications=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_CACHE_PUBLICATIONS
            ),
            budget_refusals=_count(counters, _comma_keys.COMMA_BUDGET_REFUSALS),
            certificate_budget_refusals=_count(
                counters, _comma_keys.COMMA_CERTIFICATE_BUDGET_REFUSALS
            ),
            index_read_bytes=_count(counters, _comma_keys.COMMA_INDEX_READ_BYTES),
            index_block_read_bytes=_count(
                counters, _comma_keys.COMMA_INDEX_BLOCK_READ_BYTES
            ),
            index_shared_block_hits=_count(
                counters, _comma_keys.COMMA_INDEX_SHARED_BLOCK_HITS
            ),
            index_cycle_decodes=_count(counters, _comma_keys.COMMA_INDEX_CYCLE_DECODES),
            index_prefix_decodes=_count(
                counters, _comma_keys.COMMA_INDEX_PREFIX_DECODES
            ),
            index_round_hits=_count(counters, _comma_keys.COMMA_INDEX_ROUND_HITS),
            index_round_decodes=_count(counters, _comma_keys.COMMA_INDEX_ROUND_DECODES),
            writer_completions=_count(counters, _comma_keys.COMMA_WRITER_COMPLETIONS),
            resolved_value_hits=_count(counters, _comma_keys.COMMA_RESOLVED_VALUE_HITS),
        )


@dataclass(frozen=True, slots=True)
class TemporalResources:
    """Whole-ledger retention; these counts are never attributed to one lane."""

    entries: int | None = None
    nodes: int | None = None
    peak_entries: int | None = None
    peak_nodes: int | None = None
    audit_complete: bool | None = None
    accounting_mismatch: int | None = None


@dataclass(frozen=True, slots=True)
class TemporalReportingWork:
    """Measured reporting traversal, separate from computational work."""

    captured_counter_items: int | None = None
    captured_mapping_bytes: int | None = None
    projected_counter_items: int | None = None
    inspected_inventory_rows: int | None = None


@dataclass(frozen=True, slots=True)
class TemporalMacrocellWork:
    """Semantic interning and occurrence application are separate reuse lanes.

    ``max_level`` is log2 of represented family transitions (D8 is level 3),
    never an archive-specific level relative to its bootstrap size. A semantic
    hit alone makes no claim that occurrence construction was avoided.
    """

    family: str
    index_unit: str
    cache_scope: str
    semantic: TemporalReuseLane
    occurrence: TemporalReuseLane
    source_action: TemporalReuseLane = field(default_factory=TemporalReuseLane)
    joint_action: TemporalReuseLane = field(default_factory=TemporalReuseLane)
    mixed_action: CompleteActionReuse = field(default_factory=CompleteActionReuse)
    outer_observer: TemporalReuseLane = field(default_factory=TemporalReuseLane)
    width_projection: TemporalReuseLane = field(default_factory=TemporalReuseLane)
    outer_observer_scope: str | None = None
    merges: int | None = None
    max_level: int | None = None
    primitive_steps: int | None = None
    spatial_leaf_visits: int | None = None
    operand_bits: int | None = None
    key_operand_bits: int | None = None
    cold_child_discoveries: int | None = None
    coefficient_compositions: int | None = None
    occurrence_frontier_joins: int | None = None
    gain_local_hits: int | None = None
    gain_process_hits: int | None = None
    gain_key_operand_bits: int | None = None
    gain_construction_operand_bits: int | None = None
    gain_validation_operand_bits: int | None = None
    gain_bypasses: int | None = None
    capacity_bypasses: int | None = None
    output_region_visits: int | None = None
    emitted_digits: int | None = None
    failed_work: int | None = None


@dataclass(frozen=True, slots=True)
class TemporalAffineWidth:
    """Charged exact width comparisons, distinct from growth or emitted digits."""

    requests: int | None = None
    operand_bits: int | None = None
    interval_checks: int | None = None
    refinements: int | None = None
    exact_boundaries: int | None = None
    failures: int | None = None


@dataclass(frozen=True, slots=True)
class TemporalExecutionDiagnostics:
    """Compact schema-eight view beside the preserved raw work counters."""

    schema_version: int = METRICS_SCHEMA_VERSION
    action: TemporalReuseLane = field(default_factory=TemporalReuseLane)
    application: TemporalReuseLane = field(default_factory=TemporalReuseLane)
    projection: TemporalReuseLane = field(default_factory=TemporalReuseLane)
    construction: TemporalConstruction = TemporalConstruction()
    demand: TemporalDemand = TemporalDemand()
    stream: TemporalStreamDemand = TemporalStreamDemand()
    observations: TemporalObservations = TemporalObservations()
    growth_readout: TemporalGrowthReadout = TemporalGrowthReadout()
    affine_width: TemporalAffineWidth = TemporalAffineWidth()
    family_work: tuple[TemporalFamilyWork, ...] = ()
    macrocells: tuple[TemporalMacrocellWork, ...] = ()
    comma: TemporalCommaWork = TemporalCommaWork()
    cellular: tuple[CellularTemporalWork, ...] = ()
    resources: TemporalResources = TemporalResources()
    reporting: TemporalReportingWork = TemporalReportingWork()
    rendering: TemporalRenderingWork = TemporalRenderingWork()
