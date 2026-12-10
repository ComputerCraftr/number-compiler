"""Contract the checked physical prefix to the Comma clock origin."""

from __future__ import annotations

from contextlib import AbstractContextManager
from math import gcd
from typing import TYPE_CHECKING

from number_compiler.resources.ledger import LedgerReservation
from number_compiler.sequences.comma.arithmetic import comma_children, decimal_sector
from number_compiler.sequences.comma.crt_source_geometry import (
    Chart,
    SourceSectorGeometry,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_EXPONENT,
    ORIGIN_INDEX,
    Charge,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
    from number_compiler.sequences.comma.source_cycle_store import PrefixProgram


def origin_group(
    source: IndexedSourceCycle, work: Charge, bits: Charge
) -> tuple[int, int, int]:
    """Join the initial checked prefix and local chart actions through the first fork."""
    group = group_source_prefix(
        source.clock_prefix_program(work), source.clock_scratch(), work, bits
    )
    source.require_active()
    return group


def group_source_prefix(
    prefix: PrefixProgram,
    scratch_scope: AbstractContextManager[LedgerReservation],
    work: Charge,
    bits: Charge,
) -> tuple[int, int, int]:
    """Contract the same checked prefix in generation and source admission."""
    physical = prefix.startup[-1]
    elapsed = seams = len(prefix.startup) - 1
    cycles = residual = 0
    for row in prefix.sectors:
        work(1)
        if row.source != physical:
            raise PermissionError("Comma clock prefix lost its next source")
        complete, partial = divmod(row.duration - 1, 10 // gcd(row.leading, 10))
        cycles += complete
        residual += partial
        seams += 1
        elapsed += row.duration
        physical = row.target

    entry = decimal_sector(physical)
    exponent = entry.exponent
    scale = entry.scale
    chart: Chart = ("Entry", entry.leading, physical - entry.leading * scale)
    with scratch_scope as scratch:
        geometry = SourceSectorGeometry(
            work, lambda nodes: scratch.reserve(nodes=nodes)
        )
        while exponent <= ORIGIN_EXPONENT:
            work(1)
            bits(4 * exponent + 1)
            arc, duration = geometry.physical_arc(chart, exponent, scale)
            period = 10 // gcd(chart[1], 10)
            phase_cycles = arc.cycles_scale * scale + arc.cycles_constant
            if (
                duration.denominator != 1
                or duration < 1
                or phase_cycles.denominator != 1
                or phase_cycles < 0
                or not 0 <= arc.prefix < period
                or duration - 1 != phase_cycles * period + arc.prefix
            ):
                raise PermissionError("Comma clock prefix has inconsistent grouping")
            elapsed += int(duration)
            cycles += int(phase_cycles)
            residual += arc.prefix
            seams += 1
            terminal = (chart[1] + 1) * scale - arc.terminal_headroom
            target = arc.target
            if target is None:
                if (
                    exponent != ORIGIN_EXPONENT
                    or elapsed != ORIGIN_INDEX - 1
                    or comma_children(terminal) != (2 * scale - 1, 2 * scale)
                ):
                    raise PermissionError("Comma clock prefix missed its checked fork")
                return cycles, residual, seams
            if (arc.advance, target[1]) <= (0, chart[1]) or arc.advance not in (0, 1):
                raise PermissionError(
                    "Comma clock prefix did not advance in chart order"
                )
            children = comma_children(terminal)
            target_scale = scale * 10 if arc.advance else scale
            if children != (target[1] * target_scale + target[2],):
                raise PermissionError("Comma clock prefix lost its physical successor")
            exponent += arc.advance
            scale = target_scale
            chart = target

    raise PermissionError("Comma clock prefix escaped its checked origin")
