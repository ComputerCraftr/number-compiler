"""Account for source work and fixed workspace of the optional rotor."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.resources.metric_keys import arithmetic_carry as carry_keys

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.temporal_cone import (
        CarrySpacetimePower,
        TemporalSquareStats,
    )
    from number_compiler.resources.ledger import ResourceLedger


def publish_rotor_stats(ledger: ResourceLedger, stats: TemporalSquareStats) -> None:
    """Publish actual rotor work separately from the existing native batch."""
    for key, count in (
        (carry_keys.REFLECTED_H_ROTOR_SPLICES, stats.cyclic_rotor_splices),
        (carry_keys.REFLECTED_H_ROTOR_COMPOSITIONS, stats.cyclic_rotor_compositions),
        (carry_keys.REFLECTED_H_ROTOR_EDGE_CELLS, stats.cyclic_rotor_edge_cells),
        (carry_keys.REFLECTED_H_ROTOR_SOURCE_CELLS, stats.cyclic_rotor_source_cells),
        (
            carry_keys.REFLECTED_H_ROTOR_STACK_ARRAY_BYTES,
            stats.cyclic_rotor_stack_array_bytes,
        ),
        (
            carry_keys.REFLECTED_H_ROTOR_WITNESS_COMPARISONS,
            stats.cyclic_rotor_witness_comparisons,
        ),
    ):
        if count:
            ledger.bump(key, count)


def retire_padded_h_power(
    bank: CarrySpacetimePower, ledger: ResourceLedger, transitions: int
) -> None:
    try:
        stats = bank.stats
        ledger.bump(carry_keys.REFLECTED_H_PRIMITIVE_TRANSITIONS, transitions)
        ledger.bump(carry_keys.REFLECTED_H_COMPUTED_CONES, stats.temporal_cones)
        ledger.bump(
            carry_keys.REFLECTED_H_CYCLIC_NATIVE_BATCHES, stats.cyclic_native_batches
        )
        ledger.bump(
            carry_keys.REFLECTED_H_CYCLIC_NATIVE_STEPS, stats.cyclic_native_steps
        )
        ledger.bump(
            carry_keys.REFLECTED_H_CYCLIC_NATIVE_SKIPPED, stats.cyclic_native_skipped
        )
        ledger.bump(carry_keys.REFLECTED_H_REUSED_CONES, stats.reused_cones)
        ledger.bump(
            carry_keys.REFLECTED_H_CYCLIC_ACTION_MISSES, stats.cyclic_action_misses
        )
        ledger.bump(carry_keys.REFLECTED_H_CYCLIC_ACTION_HITS, stats.cyclic_action_hits)
        publish_rotor_stats(ledger, stats)
        ledger.bump(carry_keys.REFLECTED_H_CYCLIC_LOCAL_CELLS, stats.cyclic_local_cells)
        ledger.bump(
            carry_keys.REFLECTED_H_CYCLIC_CONE_SHORTCUTS, stats.cyclic_cone_shortcuts
        )
    finally:
        bank.release_temporary_storage()
