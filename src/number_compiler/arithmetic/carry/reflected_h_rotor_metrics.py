"""Account for source work and fixed workspace of the optional rotor."""

import os
from typing import TYPE_CHECKING

from number_compiler.arithmetic.carry.reflected_h_periodic import periodic_cell_parts
from number_compiler.resources.metric_keys import arithmetic_carry as carry_keys

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.temporal_cone import TemporalSquareStats
    from number_compiler.resources.ledger import ResourceLedger


def observed_periodic_cell_parts(
    cells: tuple[int, ...], ledger: "ResourceLedger"
) -> tuple[int, int, int] | None:
    """Count actual source comparisons only when the experiment is requested."""
    if os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_PERIODIC_ROTOR") != "1":
        return periodic_cell_parts(cells)
    comparisons: list[int] = []
    result = periodic_cell_parts(cells, comparisons=comparisons)
    ledger.bump(carry_keys.REFLECTED_H_ROTOR_INLET_CELLS, len(cells))
    ledger.bump(carry_keys.REFLECTED_H_ROTOR_PERIOD_COMPARISONS, comparisons[0])
    return result


def publish_rotor_stats(ledger: "ResourceLedger", stats: "TemporalSquareStats") -> None:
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
