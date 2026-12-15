"""Source-bound native C0 inlet issued by mixed-radix carry-face contraction.

The finite local relation is shared with the native Rev10 diagonal atlas.
This replaces quartet acquisition only on the two existing joined-cut charts;
no return is inferred from a marker, a phase table, or an unsigned parity.
"""

from __future__ import annotations

import os
from typing import TYPE_CHECKING, Protocol, cast

from number_compiler.arithmetic.automata.mixed_radix_carry import (
    CARRY_FACTOR_WORK_LIMIT,
    CARRY_FACTOR_WORKSPACE_WORDS,
    compile_carry_support,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import double_reverse as keys

from .packed_c0_aperture import PackedC0Aperture, reverse_double_digits
from .temporal_mixed_adic_consumer import source_entry_word

if TYPE_CHECKING:
    from .c0_pointed_aperture import C0PointedDemand, SuffixGeometry


class _DiagonalKernel(Protocol):
    def __call__(
        self, source: bytes, support: bytes, ticks: int, count: int, cap: int, /
    ) -> tuple[bytes, bool, tuple[int, int, int, int, int, int, int, int, int]]: ...


def diagonal_kernel() -> _DiagonalKernel | None:
    if os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1":
        return None
    call = getattr(reflected_multiply_module(), "cut_diagonal_inlet", None)
    return cast(_DiagonalKernel, call) if callable(call) else None


def issue_diagonal_inlet(
    demand: C0PointedDemand,
    shape: SuffixGeometry,
    ledger: ResourceLedger,
    max_cells: int,
    call: _DiagonalKernel,
) -> PackedC0Aperture | None:
    from .c0_pointed_aperture import C0_CELL_CAP, EVEN_CUT, ODD_CUT, c0_width

    if (
        shape is not ODD_CUT
        and shape is not EVEN_CUT
        or demand.seed != 1
        or demand.generation != shape.anchor
        or demand.position != 0
        or demand.max_state_bits < 4096
        or not 0 < max_cells <= C0_CELL_CAP
    ):
        return None
    even = shape is EVEN_CUT
    start = 9 + int(even)
    # Preserve the former admission policy. The new issuer actually
    # consumes only the 9/10-tick seed entry, not a literal prefix of this size.
    pairs, tail = divmod(shape.anchor - start, 4)
    full = min(pairs, (shape.cells - 5) // 2)
    prefix = start + 4 * full + (2 if tail and 5 + 2 * pairs <= shape.cells else 0)
    if demand.max_steps < prefix or max_cells <= 19 + 5 * int(even):
        return None
    source = source_entry_word(1, 9, max_state_bits=4096)
    if source is None:
        return None
    entry, digits, source_cells = source
    if entry.generation != 9 or entry.phase != 1 or digits != (2, 4, 3, 7, 1):
        raise ValueError("foreign C0 diagonal seed entry")
    if even:
        digits = reverse_double_digits(digits)
        source_cells += 5
    # The only compiled factor table is local and source-independent. It
    # is used by the unresolved fringe gates, not evaluated after acquiring
    # them. No phase-indexed action or coefficient vector is retained.
    if max_cells - source_cells < CARRY_FACTOR_WORK_LIMIT:
        return None
    factor_owner = ledger.register("C0-carry-factor-workspace", "observer-scratch")
    try:
        with LedgerReservation(ledger, factor_owner) as scratch:
            scratch.reserve(nodes=CARRY_FACTOR_WORKSPACE_WORDS, entries=1)
            support = compile_carry_support(CARRY_FACTOR_WORK_LIMIT)
    except BlockContextBudgetExceeded:
        # Fixed preflight allocation; never open the old source on refusal.
        ledger.bump(keys.DOUBLE_REVERSE_C0_DIAGONAL_REFUSALS)
        return None
    finally:
        ledger.mark_disposed(factor_owner)
    ledger.bump(keys.DOUBLE_REVERSE_C0_CARRY_FACTOR_WORK, support.work)
    ledger.bump(keys.DOUBLE_REVERSE_C0_CARRY_CAUCHY_EVALS, support.evaluations)
    old_width = ledger.counters.get(keys.DOUBLE_REVERSE_C0_CARRY_SEPARATOR, 0)
    if support.separator > old_width:
        ledger.bump(
            keys.DOUBLE_REVERSE_C0_CARRY_SEPARATOR, support.separator - old_width
        )
    remaining = max_cells - source_cells - support.work
    owner = ledger.register("C0-diagonal-inlet-workspace", "observer-scratch")
    try:
        with LedgerReservation(ledger, owner) as scratch:
            # Static native atlas is shared read-only. Include it anyway in
            # the existing query workspace envelope, with ABI result copies.
            scratch.reserve(nodes=3200, entries=1)
            packed, refused, stats = call(
                bytes(digits),
                support.table,
                shape.anchor - start,
                shape.inlet,
                remaining,
            )
    finally:
        ledger.mark_disposed(owner)
    tiles, fringe, free, visits, reads, writes, represented, charged, peak = stats
    if (
        any(type(v) is not int or v < 0 for v in stats)
        or type(refused) is not bool
        or type(packed) is not bytes
        or charged > remaining
        or represented != 16 * tiles + fringe
        or visits < tiles + free
        or charged < tiles + fringe + free + visits + reads + writes
        or peak > demand.max_state_bits
    ):
        raise ValueError("invalid C0 diagonal work receipt")
    for metric, value in zip(
        (
            keys.DOUBLE_REVERSE_C0_DIAGONAL_TILES,
            keys.DOUBLE_REVERSE_C0_DIAGONAL_FRINGE,
            keys.DOUBLE_REVERSE_C0_DIAGONAL_FREE,
            keys.DOUBLE_REVERSE_C0_DIAGONAL_VISITS,
            keys.DOUBLE_REVERSE_C0_DIAGONAL_RANK_READS,
            keys.DOUBLE_REVERSE_C0_DIAGONAL_RANK_WRITES,
            keys.DOUBLE_REVERSE_C0_DIAGONAL_REPRESENTED,
            keys.DOUBLE_REVERSE_C0_DIAGONAL_CHARGED,
        ),
        stats[:8],
        strict=True,
    ):
        ledger.bump(metric, value)
    ledger.bump(
        keys.DOUBLE_REVERSE_C0_PACKED_CELL_EVALUATIONS, source_cells + tiles + fringe
    )
    old_peak = ledger.counters.get(keys.DOUBLE_REVERSE_C0_PACKED_PEAK_LIVE_BITS, 0)
    if peak > old_peak:
        ledger.bump(keys.DOUBLE_REVERSE_C0_PACKED_PEAK_LIVE_BITS, peak - old_peak)
    if refused:
        ledger.bump(keys.DOUBLE_REVERSE_C0_DIAGONAL_REFUSALS)
        return None
    if (
        len(packed) != (shape.inlet + 1) // 2
        or not packed[0] & 15
        or any(v & 15 > 9 or v >> 4 > 9 for v in packed)
        or shape.inlet % 2
        and packed[-1] >> 4
        or peak != 4096
    ):
        raise ValueError("invalid C0 diagonal selected inlet")
    return PackedC0Aperture(
        seed=1,
        generation=shape.anchor,
        width=c0_width(5, 1, shape.anchor - 9),
        phase=shape.anchor % 4,
        digit_count=shape.inlet,
        packed_digits=packed,
        source_generation=9,
        source_cells=source_cells,
        physical_prefix_steps=start,
        quartet_sweeps=0,
        quiet_pairs=0,
        mask_evaluations=source_cells + tiles + fringe,
        charged_cells=source_cells + support.work + charged,
        frontier_payload_bytes=464,
        frontier_object_bytes=512,
        live_payload_bits=peak,
        action_setup_operations=support.work,
        action_workspace_bytes=8 * CARRY_FACTOR_WORKSPACE_WORDS,
    )
