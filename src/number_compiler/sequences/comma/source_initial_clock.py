"""Exact grouping and first stop from the admitted initial source chart."""

from __future__ import annotations

from collections.abc import Callable
from typing import TYPE_CHECKING

from number_compiler.sequences.comma.arithmetic import (
    comma_children,
    cycle_transfer,
    phase_prefix_displacement_from_transfer,
)
from number_compiler.sequences.comma.crt_origin_group import origin_group
from number_compiler.sequences.comma.crt_source_geometry import (
    Chart,
    SourceSectorGeometry,
)
from number_compiler.sequences.comma.source_clock_observation import ClockRead
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease
from number_compiler.sequences.comma.source_initial_action import (
    INITIAL_SOURCE,
    INITIAL_STOP_OFFSET,
    INITIAL_VALUE,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    ORIGIN_EXPONENT,
    ORIGIN_INDEX,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle

# Comma_Symbolic_N2_Three_Decades checks this first fork after two crossings.
_FIRST_STOP_EXPONENT = ORIGIN_EXPONENT + 2


def read_initial_clock(
    lease: SourceCycleLease,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> ClockRead:
    """Follow the initial checked sector actions without acquiring future rounds."""
    with lease.checked_index() as source:
        result = _read_initial(source, index, work, bits, collect=True)
        lease.require_active()
        return result


def read_initial_value(
    source: IndexedSourceCycle,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> int:
    """Project the checked initial action without acquiring clock prefix counts."""
    return _read_initial(source, index, work, bits, collect=False).value


def _read_initial(
    source: IndexedSourceCycle,
    index: int,
    work: Callable[[int], None],
    bits: Callable[[int], None],
    *,
    collect: bool,
) -> ClockRead:
    offset = index - ORIGIN_INDEX
    if not 0 <= offset <= INITIAL_STOP_OFFSET:
        raise ValueError("clock cut is outside the admitted initial interval")
    revision = source.export_revision()
    recipe = source.initial_source_round((ORIGIN_EXPONENT, INITIAL_SOURCE), work)
    first, last = recipe[0][0], recipe[0][-1]
    if first.source != INITIAL_SOURCE or last.action != "Cross":
        raise PermissionError("initial clock has a foreign source or crossing")
    cycles, prefix, seams = origin_group(source, work, bits) if collect else (0, 0, 0)
    chart: Chart = ("Near", INITIAL_SOURCE[1], INITIAL_SOURCE[3])
    exponent = ORIGIN_EXPONENT
    scale = 10**exponent
    remaining, elapsed = offset, 0
    value = None
    represented = ORIGIN_INDEX - 1
    with source.clock_scratch() as scratch:
        geometry = SourceSectorGeometry(
            work, lambda nodes: scratch.reserve(nodes=nodes)
        )
        while exponent <= _FIRST_STOP_EXPONENT:
            work(1)
            bits(4 * exponent + 16)
            kind, leading, coordinate = chart
            boundary = (leading + 1) * scale
            entered = (
                boundary - coordinate
                if kind == "Near"
                else leading * scale + coordinate
            )
            arc, duration = geometry.physical_arc(chart, exponent, scale)
            if duration.denominator != 1 or duration < 1:
                raise PermissionError("initial clock has no exact sector duration")
            strict = int(duration) - 1
            if value is None:
                transfer = cycle_transfer(leading, entered % 10)
                if collect:
                    whole, partial = divmod(min(remaining, strict), transfer.period)
                    cycles += whole
                    prefix += partial
                if remaining <= strict:
                    represented += elapsed + remaining
                    value = entered + phase_prefix_displacement_from_transfer(
                        transfer, remaining
                    )
                else:
                    seams += int(collect)
                    remaining -= int(duration)

            terminal = boundary - arc.terminal_headroom
            children = comma_children(terminal)
            target, fork = arc.target, arc.fork
            if target is None:
                if (
                    value is None
                    or represented != index - 1
                    or elapsed + strict != INITIAL_STOP_OFFSET
                    or (offset == INITIAL_STOP_OFFSET and value != terminal)
                    or exponent != _FIRST_STOP_EXPONENT
                    or fork is None
                    or fork != leading + 1
                    or children != (boundary - 1, boundary)
                ):
                    raise PermissionError("initial clock missed its ordered first fork")
                if revision is None or source.export_revision() != revision:
                    raise PermissionError(
                        "initial clock lost its stable source revision"
                    )
                source.require_active()
                stop = (
                    INITIAL_VALUE,
                    terminal,
                    elapsed + strict,
                    offset,
                    exponent - ORIGIN_EXPONENT,
                    exponent,
                    fork,
                )
                return ClockRead(value, cycles, prefix, seams, represented, stop, False)

            advance = arc.advance
            if advance not in (0, 1) or (advance, target[1]) <= (0, leading):
                raise PermissionError("initial clock lost its directed sector progress")
            target_scale = scale * 10 if advance else scale
            if children != (target[1] * target_scale + target[2],):
                raise PermissionError("initial clock lost its physical successor")
            if (
                advance
                and exponent == ORIGIN_EXPONENT
                and (last.successor != ("Entry", target[1], 1, target[2]))
            ):
                raise PermissionError("initial clock differs from its checked crossing")
            elapsed += int(duration)
            chart, scale, exponent = target, target_scale, exponent + advance
    raise PermissionError("initial clock escaped its checked first fork")
